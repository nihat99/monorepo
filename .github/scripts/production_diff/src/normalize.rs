//! Normalizes a Rust source file to what the shipping build contains.
//!
//! Items that a build without the formal cfgs (`test`, `lawful`, the `fuzz` and `fuzzing`
//! features) never compiles are removed, so that a change to them cannot differ from the
//! baseline. The rest is printed with prettyplease, which ignores formatting and comments.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::{
    Attribute, Expr, ExprLit, ImplItem, Item, Lit, Meta, Stmt, Token, TraitItem, Visibility,
    parse::{ParseStream, Parser},
    parse_quote,
    punctuated::Punctuated,
    visit_mut::{self, VisitMut},
};

/// The marker that replaces an attribute that must not be compared.
const REMOVED: &str = "__formal_removed";

/// The cfg atoms that only the formal and fuzz builds set.
const FORMAL_ATOMS: &[&str] = &["test", "lawful"];
const FORMAL_FEATURES: &[&str] = &["fuzz", "fuzzing"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tri {
    True,
    False,
    Unknown,
}

/// Evaluates a cfg predicate in a build with every formal atom false and every other atom unknown.
fn eval(meta: &Meta) -> Tri {
    match meta {
        Meta::Path(path) => {
            if FORMAL_ATOMS.iter().any(|atom| path.is_ident(atom)) {
                Tri::False
            } else {
                Tri::Unknown
            }
        }
        Meta::NameValue(nv) => {
            if nv.path.is_ident("feature")
                && let Expr::Lit(ExprLit {
                    lit: Lit::Str(name),
                    ..
                }) = &nv.value
                && FORMAL_FEATURES.contains(&name.value().as_str())
            {
                return Tri::False;
            }
            Tri::Unknown
        }
        Meta::List(list) => {
            let Ok(nested) = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            else {
                return Tri::Unknown;
            };
            let values: Vec<Tri> = nested.iter().map(eval).collect();
            if list.path.is_ident("all") {
                if values.contains(&Tri::False) {
                    Tri::False
                } else if values.iter().all(|value| *value == Tri::True) {
                    Tri::True
                } else {
                    Tri::Unknown
                }
            } else if list.path.is_ident("any") {
                if values.contains(&Tri::True) {
                    Tri::True
                } else if values.iter().all(|value| *value == Tri::False) {
                    Tri::False
                } else {
                    Tri::Unknown
                }
            } else if list.path.is_ident("not") {
                match values.first() {
                    Some(Tri::False) => Tri::True,
                    Some(Tri::True) => Tri::False,
                    _ => Tri::Unknown,
                }
            } else {
                Tri::Unknown
            }
        }
    }
}

/// A cfg predicate after substituting what the shipping build knows.
#[allow(clippy::large_enum_variant)]
enum Simplified {
    True,
    False,
    Pred(Meta),
}

/// Substitutes every formal atom by false and drops what that decides: in the shipping build,
/// all(feature = "std", not(lawful)) is feature = "std", and not(lawful) alone always holds.
fn simplify(meta: &Meta) -> Simplified {
    use Simplified::{False, Pred, True};
    match meta {
        Meta::Path(path) if FORMAL_ATOMS.iter().any(|atom| path.is_ident(atom)) => False,
        Meta::NameValue(nv)
            if nv.path.is_ident("feature")
                && matches!(
                    &nv.value,
                    Expr::Lit(ExprLit { lit: Lit::Str(name), .. })
                        if FORMAL_FEATURES.contains(&name.value().as_str())
                ) =>
        {
            False
        }
        Meta::List(list) => {
            let Ok(nested) = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            else {
                return Pred(meta.clone());
            };
            let parts: Vec<Simplified> = nested.iter().map(simplify).collect();
            let is_all = list.path.is_ident("all");
            let is_any = list.path.is_ident("any");
            if is_all || is_any {
                let absorbing = !is_all;
                let mut kept: Vec<Meta> = Vec::new();
                for part in parts {
                    match part {
                        True if absorbing => return True,
                        False if !absorbing => return False,
                        True | False => {}
                        Pred(meta) => kept.push(meta),
                    }
                }
                return match kept.len() {
                    0 => {
                        if is_all {
                            True
                        } else {
                            False
                        }
                    }
                    1 => Pred(kept.remove(0)),
                    _ => {
                        let path = &list.path;
                        Pred(parse_quote!(#path(#(#kept),*)))
                    }
                };
            }
            if list.path.is_ident("not") && parts.len() == 1 {
                return match parts.into_iter().next().unwrap() {
                    True => False,
                    False => True,
                    Pred(meta) => Pred(parse_quote!(not(#meta))),
                };
            }
            Pred(meta.clone())
        }
        _ => Pred(meta.clone()),
    }
}

/// Whether a `cfg` attribute among `attrs` is false in the shipping build.
fn gated(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg")
            && attr
                .parse_args::<Meta>()
                .is_ok_and(|meta| eval(&meta) == Tri::False)
    })
}

fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

fn impl_item_attrs(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(i) => &i.attrs,
        ImplItem::Fn(i) => &i.attrs,
        ImplItem::Type(i) => &i.attrs,
        ImplItem::Macro(i) => &i.attrs,
        _ => &[],
    }
}

fn trait_item_attrs(item: &TraitItem) -> &[Attribute] {
    match item {
        TraitItem::Const(i) => &i.attrs,
        TraitItem::Fn(i) => &i.attrs,
        TraitItem::Type(i) => &i.attrs,
        TraitItem::Macro(i) => &i.attrs,
        _ => &[],
    }
}

/// The parts of a `stability_scope!(LEVEL [, cfg(predicate)] { items })` invocation.
struct Scope {
    header: TokenStream,
    predicate: Option<Meta>,
    items: Vec<Item>,
}

fn is_scope(mac: &syn::Macro) -> bool {
    mac.path
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "stability_scope")
}

fn parse_scope(tokens: TokenStream) -> Option<Scope> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let (TokenTree::Group(body), header) = tokens.split_last()? else {
        return None;
    };
    if body.delimiter() != Delimiter::Brace {
        return None;
    }
    let items = (|input: ParseStream| {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse::<Item>()?);
        }
        Ok(items)
    })
    .parse2(body.stream())
    .ok()?;
    let mut predicate = None;
    for pair in header.windows(2) {
        if let (TokenTree::Ident(name), TokenTree::Group(group)) = (&pair[0], &pair[1])
            && name == "cfg"
            && group.delimiter() == Delimiter::Parenthesis
        {
            predicate = syn::parse2::<Meta>(group.stream()).ok();
        }
    }
    Some(Scope {
        header: header.iter().cloned().collect(),
        predicate,
        items,
    })
}

fn item_gated(item: &Item) -> bool {
    if gated(item_attrs(item)) {
        return true;
    }
    if let Item::Macro(item) = item
        && is_scope(&item.mac)
        && let Some(scope) = parse_scope(item.mac.tokens.clone())
        && let Some(predicate) = &scope.predicate
    {
        return eval(predicate) == Tri::False;
    }
    false
}

/// Turns every `stability_scope!` invocation into a module that carries its level and cfg in an
/// attribute, so that its items are compared one by one like any others.
fn expand_scopes(items: &mut [Item]) {
    for item in items {
        if let Item::Macro(invocation) = item
            && is_scope(&invocation.mac)
            && let Some(scope) = parse_scope(invocation.mac.tokens.clone())
        {
            let (header, inner) = (scope.header, scope.items);
            *item = parse_quote! {
                #[__stability_scope(#header)]
                mod __stability_scope {
                    #(#inner)*
                }
            };
        }
    }
}

fn stmt_gated(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Local(local) => gated(&local.attrs),
        Stmt::Item(item) => item_gated(item),
        Stmt::Macro(mac) => gated(&mac.attrs),
        Stmt::Expr(..) => false,
    }
}

fn retain<T: Clone, P: Default>(items: &mut Punctuated<T, P>, keep: impl Fn(&T) -> bool) {
    *items = items.iter().filter(|item| keep(item)).cloned().collect();
}

struct Normalizer {
    docs: bool,
    visibility: bool,
}

impl VisitMut for Normalizer {
    fn visit_file_mut(&mut self, file: &mut syn::File) {
        file.items.retain(|item| !item_gated(item));
        expand_scopes(&mut file.items);
        visit_mut::visit_file_mut(self, file);
    }

    fn visit_item_mod_mut(&mut self, module: &mut syn::ItemMod) {
        if let Some((_, items)) = &mut module.content {
            items.retain(|item| !item_gated(item));
            expand_scopes(items);
        }
        visit_mut::visit_item_mod_mut(self, module);
    }

    fn visit_item_impl_mut(&mut self, item: &mut syn::ItemImpl) {
        item.items.retain(|item| !gated(impl_item_attrs(item)));
        visit_mut::visit_item_impl_mut(self, item);
    }

    fn visit_item_trait_mut(&mut self, item: &mut syn::ItemTrait) {
        item.items.retain(|item| !gated(trait_item_attrs(item)));
        visit_mut::visit_item_trait_mut(self, item);
    }

    fn visit_item_foreign_mod_mut(&mut self, item: &mut syn::ItemForeignMod) {
        item.items.retain(|item| match item {
            syn::ForeignItem::Fn(i) => !gated(&i.attrs),
            syn::ForeignItem::Static(i) => !gated(&i.attrs),
            syn::ForeignItem::Type(i) => !gated(&i.attrs),
            _ => true,
        });
        visit_mut::visit_item_foreign_mod_mut(self, item);
    }

    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        block.stmts.retain(|stmt| !stmt_gated(stmt));
        visit_mut::visit_block_mut(self, block);
    }

    fn visit_item_enum_mut(&mut self, item: &mut syn::ItemEnum) {
        retain(&mut item.variants, |variant| !gated(&variant.attrs));
        visit_mut::visit_item_enum_mut(self, item);
    }

    fn visit_fields_named_mut(&mut self, fields: &mut syn::FieldsNamed) {
        retain(&mut fields.named, |field| !gated(&field.attrs));
        visit_mut::visit_fields_named_mut(self, fields);
    }

    fn visit_fields_unnamed_mut(&mut self, fields: &mut syn::FieldsUnnamed) {
        retain(&mut fields.unnamed, |field| !gated(&field.attrs));
        visit_mut::visit_fields_unnamed_mut(self, fields);
    }

    fn visit_expr_match_mut(&mut self, expr: &mut syn::ExprMatch) {
        expr.arms.retain(|arm| !gated(&arm.attrs));
        visit_mut::visit_expr_match_mut(self, expr);
    }

    fn visit_expr_struct_mut(&mut self, expr: &mut syn::ExprStruct) {
        retain(&mut expr.fields, |field| !gated(&field.attrs));
        visit_mut::visit_expr_struct_mut(self, expr);
    }

    fn visit_attribute_mut(&mut self, attr: &mut Attribute) {
        if attr.path().is_ident("cfg")
            && matches!(attr.style, syn::AttrStyle::Outer)
            && let Ok(meta) = attr.parse_args::<Meta>()
        {
            match simplify(&meta) {
                Simplified::True => *attr = parse_quote!(#[__formal_removed]),
                Simplified::Pred(simplified) => *attr = parse_quote!(#[cfg(#simplified)]),
                Simplified::False => {}
            }
        }
        let removed = if attr.path().is_ident("cfg_attr") {
            attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                .ok()
                .and_then(|args| args.first().map(eval))
                == Some(Tri::False)
        } else {
            !self.docs && attr.path().is_ident("doc")
        };
        if removed {
            *attr = match attr.style {
                syn::AttrStyle::Outer => parse_quote!(#[__formal_removed]),
                syn::AttrStyle::Inner(_) => parse_quote!(#![__formal_removed]),
            };
        }
        visit_mut::visit_attribute_mut(self, attr);
    }

    fn visit_visibility_mut(&mut self, visibility: &mut Visibility) {
        if self.visibility {
            *visibility = Visibility::Inherited;
        }
    }
}

/// The shipping build's view of `source`: formal-only items removed, printed canonically. With
/// `visibility`, every visibility is erased as well, to tell a visibility-only change apart.
pub fn normalize(source: &str, docs: bool, visibility: bool) -> Result<String, String> {
    let mut file = syn::parse_file(source).map_err(|err| err.to_string())?;
    Normalizer { docs, visibility }.visit_file_mut(&mut file);
    let printed = prettyplease::unparse(&file);
    let printed = printed.replace("#[__formal_removed] ", "");
    let mut out = String::new();
    for line in printed.lines() {
        if line.trim().contains(REMOVED) && line.trim().ends_with("]") {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::normalize;

    fn same(a: &str, b: &str) -> bool {
        normalize(a, false, false).unwrap() == normalize(b, false, false).unwrap()
    }

    #[test]
    fn formal_items_are_ignored() {
        let base = "pub struct A { x: u8 }\nimpl A { fn f(&self) {} }\n";
        let head = r##"
            pub struct A { x: u8 }
            impl A {
                fn f(&self) {}
                #[cfg(lawful)]
                pub(super) fn new(x: u8) -> Self { Self { x } }
            }
            #[cfg(any(test, feature = "fuzz", lawful))]
            impl Clone for A { fn clone(&self) -> Self { Self { x: self.x } } }
            #[cfg(lawful)]
            mod formal;
            #[cfg(test)]
            mod tests { fn t() {} }
        "##;
        assert!(same(base, head));
    }

    #[test]
    fn production_changes_are_not_ignored() {
        let base = "fn f() -> u8 { 1 }\n";
        assert!(!same(base, "fn f() -> u8 { 2 }\n"));
        assert!(!same(base, "fn f() -> u8 { 1 }\nfn g() {}\n"));
        // not(lawful) always holds in the shipping build, so it is no change.
        assert!(same(base, "#[cfg(not(lawful))]\nfn f() -> u8 { 1 }\n"));
        assert!(!same(
            base,
            "#[cfg(feature = \"std\")]\nfn f() -> u8 { 1 }\n"
        ));
    }

    #[test]
    fn formatting_comments_and_docs_are_ignored() {
        assert!(same(
            "fn f(){let a=1;}",
            "// c\n/// doc\nfn f() {\n    let a = 1;\n}\n"
        ));
        assert!(
            normalize("/// a\nfn f() {}", true, false).unwrap()
                != normalize("/// b\nfn f() {}", true, false).unwrap()
        );
    }

    #[test]
    fn visibility_changes_are_not_ignored() {
        let (base, head) = (
            "mod proof;\nstruct S { a: u8 }\n",
            "pub(crate) mod proof;\nstruct S { pub(super) a: u8 }\n",
        );
        assert!(!same(base, head));
        assert_eq!(
            normalize(base, false, true).unwrap(),
            normalize(head, false, true).unwrap()
        );
        // A widened visibility on an item that is itself formal-only is not a change.
        assert!(same(
            base,
            "mod proof;\nstruct S { a: u8 }\n#[cfg(lawful)]\npub(super) fn f() {}\n"
        ));
    }

    #[test]
    fn cfg_attr_and_fields_and_arms() {
        let base = "#[derive(Clone)]\nstruct S { a: u8 }\nfn f(x: u8) -> u8 { match x { 0 => 1, _ => 2 } }\n";
        let head = r##"
            #[derive(Clone)]
            #[cfg_attr(lawful, derive(Debug))]
            struct S { a: u8, #[cfg(lawful)] b: u8 }
            fn f(x: u8) -> u8 { match x { 0 => 1, #[cfg(lawful)] 7 => 3, _ => 2 } }
        "##;
        assert!(same(base, head));
    }

    #[test]
    fn stability_scopes_are_compared_item_by_item() {
        let base = "stability_scope!(BETA { pub fn f() {} });\n";
        assert!(same(
            base,
            "stability_scope!(BETA { pub fn f() {} #[cfg(lawful)] pub fn g() {} });\n"
        ));
        assert!(same(
            base,
            "stability_scope!(ALPHA, cfg(any(test, feature = \"fuzz\", lawful)) { mod formal; });\nstability_scope!(BETA { pub fn f() {} });\n"
        ));
        assert!(!same(base, "stability_scope!(ALPHA { pub fn f() {} });\n"));
        assert!(!same(
            base,
            "stability_scope!(BETA { pub fn f() {} pub fn g() {} });\n"
        ));
    }

    #[test]
    fn lawful_conjuncts_are_substituted() {
        let base = "fn f() { #[cfg(feature = \"std\")] log(); }\n";
        assert!(same(
            base,
            "fn f() { #[cfg(all(feature = \"std\", not(lawful)))] log(); }\n"
        ));
        assert!(same(
            "fn f() { log(); }\n",
            "fn f() { #[cfg(not(lawful))] log(); }\n"
        ));
        assert!(!same(
            base,
            "fn f() { #[cfg(all(feature = \"alloc\", not(lawful)))] log(); }\n"
        ));
    }
}
