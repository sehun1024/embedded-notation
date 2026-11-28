# EmbeddedNotation

EmbeddedNotation is a Lean 4 library for defining domain-specific notation inside
Lean terms. Each embedded syntax category has its own grammar and precedence
rules. This library make it easy to declare a new syntax category, make a syntax inside, set parenthesizer, implement macro rules, pretty-print terms.

## Build and run the examples

From the repository root, run:

```sh
lake build
lake env lean EmbeddedNotation/TestSet.lean
```

Use `import EmbeddedNotation` in a Lean file in this project or in a project
that includes this library as a Lake dependency.

## Quick start

```lean
import EmbeddedNotation

inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

declare_embedded "⟦" expr "⟧" (antiquotation := "~")

embedded_notation:max n:num : expr => Expr.lit n
embedded_infixl:60 " + " : expr => Expr.add
embedded_infixl:70 " * " : expr => Expr.mul

example : ⟦ 1 + 2 * 3 ⟧ = Expr.add (.lit 1) (.mul (.lit 2) (.lit 3)) := rfl

example (e : Expr) : ⟦ ~e + 1 ⟧ = Expr.add e (.lit 1) := rfl
```

See [`EmbeddedNotation/TestSet.lean`](EmbeddedNotation/TestSet.lean) for more esamples.

## Commands

```
  declare_embedded str catName str ((antiquotation := str(, str)? ))?.
```
`declare_embedded` Declare a new embedded syntax category. On declaration, paranthesizer, antiquotation, and unexpander to pretty-print Lean terms are set.

```
command ::= ...
      docComment?
      attributes?
      attrKind notation(:prec)? ((name := ident))? ((priority := prio))? embeddedNotationItem* : ident : cat => term

embeddedNotationItem ::=
    | str
    | unicode(...)
    | ident(:prec)?
    | ident:ident(:prec)?
```
`embedded_notation` Define a grammar rule and its Lean expansion. Use literal tokens, operands such as `e:arg` in the current category, or explicit parsers such as `n:num`.

`embedded_prefix`, `embedded_postfix`, `embedded_infix`, `embedded_infixl`, `embedded_infixr` The Counterparts of Lean default commands. 
