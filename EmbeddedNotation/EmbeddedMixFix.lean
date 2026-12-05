/-
Copyright (c) 2026 Elimia (Sehun Kim). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elimia (Sehun Kim)
-/

module

public meta import Lean.Elab.Notation
public import EmbeddedNotation.EmbeddedNotationCore

/-! # Implementation of Embedded Notation Mixfix

Embedded Notation Version Analogue of MixFix

-/

public meta section

namespace EmbeddedNotation

open Lean Elab Command Syntax
open Lean.Parser
open Lean.Parser.Command
open Lean.Parser.Term hiding macroArg

/-- The counterpart of embedded version of `prefix` -/
def embeddedPrefix := leading_parser "embedded_prefix"
/-- The counterpart of embedded version of `infix` -/
def embeddedInfix := leading_parser "embedded_infix"
/-- The counterpart of embedded version of `infixl` -/
def embeddedInfixl := leading_parser "embedded_infixl"
/-- The counterpart of embedded version of `infixr` -/
def embeddedInfixr := leading_parser "embedded_infixr"
/-- The counterpart of embedded version of `postfix` -/
def embeddedPostfix := leading_parser "embedded_postfix"

/-- The syntax for mixfix -/
def embeddedMixfixKind :=
  embeddedPrefix <|> embeddedInfix <|> embeddedInfixl <|>
    embeddedInfixr <|> embeddedPostfix

/--
This is an analogue version of Lean default Mixfix.lean
-/
@[command_parser] def embeddedMixfix := leading_parser
  optional docComment >> optional attributes >> attrKind >> embeddedMixfixKind >>
  precedence >> optNamedName >> optNamedPrio >> ppSpace >> embeddedNotationItem >>
  atomic (" : " >> Parser.ident) >> darrow >> termParser

/--
The elaboration for mixfix definitions.
-/
@[macro embeddedMixfix] def expandEmbeddedMixfix : Macro := fun stx =>
  withAttrKindGlobal stx fun stx => do
    match stx with
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixl:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec $op rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixr:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_prefix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op arg:$prec : $cat => $f arg)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_postfix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        arg:$prec $op : $cat => $f arg)
    | _ => Macro.throwUnsupported
where
  withAttrKindGlobal (stx : Syntax) (expand : Syntax → MacroM Syntax) : MacroM Syntax := do
    let attrKind := stx[2]
    let stx := stx.setArg 2 mkAttrKindGlobal
    let expanded ← expand stx
    return expanded.setArg 2 attrKind

end EmbeddedNotation

end
