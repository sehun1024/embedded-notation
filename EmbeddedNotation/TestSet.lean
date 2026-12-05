module

public import EmbeddedNotation

public section LambdaTerms

variable (x : String) (n : Nat)
universe u

/--
Simple locally nameless lambda terms
Example from
Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/Basic.lean
 -/
inductive Term (Var : Type u)
| bvar : Nat → Term Var
| fvar : Var → Term Var
| abs  : Term Var → Term Var
| app  : Term Var → Term Var → Term Var

open Term

declare_embedded "⟪" debruijnlambda "⟫ₗ"(antiquotation := "~")

embedded_notation:35 (name := debruijnlambda_abs) "λ " e1 : debruijnlambda => Term.abs e1
embedded_notation:arg (name := debruijnlambda_app) e1:arg ppSpace e2:max : debruijnlambda => Term.app e1 e2
embedded_notation:max (name := debruijnlambda_ident) i:ident : debruijnlambda => Term.fvar i
embedded_notation:max (name := debruijnlambda_num) n:num : debruijnlambda => Term.bvar n
embedded_notation:max (name := debruijnlambda_str) s:str : debruijnlambda => Term.fvar s

example : (⟪ λ 0 1 ⟫ₗ : Term String) = Term.abs (Term.app (Term.bvar 0) (Term.bvar 1)) := rfl
example : (⟪ (λ 0) 1 2 ⟫ₗ : Term String) =
    Term.app (Term.app (Term.abs (Term.bvar 0)) (Term.bvar 1)) (Term.bvar 2) := rfl
example (x : String) (t : Term String) : ⟪ x "y" ~t ⟫ₗ =
    Term.app (Term.app (Term.fvar x) (Term.fvar "y")) t := rfl

instance {Var : Type} : Coe Nat (Term Var)
  := ⟨Term.bvar⟩

instance {Var : Type} : Coe Var (Term Var)
  := ⟨Term.fvar⟩

#check fun c d ↦ ⟪ λ 3 ~c ~(app c d) ~((1+ 5):Nat ) ⟫ₗ

#check (⟪ "" ⟫ₗ)

#check (⟪ "" ⟫ₗ : Term String)

#check (⟪ 7 ⟫ₗ : Term String)

#check (⟪ λ λ 7 "a" ⟫ₗ : Term String)

#check (app (app ⟪ "a" ⟫ₗ ⟪ "b" ⟫ₗ)  ⟪ "c" ⟫ₗ )

#check (app ⟪ "a" ⟫ₗ (app ⟪ "b" ⟫ₗ  ⟪ "c" ⟫ₗ ) )

#check (fun c d ↦ app c d)

#check (fun n ↦ ⟪ n ⟫ₗ )

#check ⟪ ~(λ a => a) ⟫ₗ

#check ⟪ ~(bvar (1+3)) ⟫ₗ

def testA := fvar "a"

#check abs testA

#check (⟪ λ (λ ~(2:Nat)) (~(3:Nat) ~(4:Nat)) ~((3:Nat)+(4:Nat)) ⟫ₗ)

#check (⟪ λ(λ2)    3 testA ⟫ₗ)

#check (⟪ λ (λ 2) 3 ~testA ⟫ₗ)

#eval (⟪ (λ λ 2) 3  ⟫ₗ : Term Nat)

#check (fun (n:Nat) (x: String) (y:Term _) ↦ (⟪ 3 (λ 5) ~y ~(fvar "xy") ~(fvar x) ~(bvar n) ⟫ₗ))

example : ⟪ (1 ~t) "x" ⟫ₗ =
    Term.app (Term.app (Term.bvar 1) t) (Term.fvar "x") := rfl

embedded_notation:max "zero" : debruijnlambda => Term.bvar 0
embedded_notation:max "one" : debruijnlambda => Term.bvar 1

/-- info: ⟪(λ zero) one⟫ₗ : Term String -/
#guard_msgs in
#check (Term.app (Term.abs (Term.bvar 0)) (Term.bvar 1) : Term String)

end LambdaTerms

section Attributes

declare_embedded "⟦" leftApplication "⟧"
embedded_notation:max n:num : leftApplication => Term.bvar n
embedded_notation:arg e1:arg ppSpace e2:max : leftApplication => Term.app e1 e2

theorem testB : (⟦ 0 1 2 ⟧ : Term String) =
    Term.app (Term.app (Term.bvar 0) (Term.bvar 1)) (Term.bvar 2) := rfl

namespace Extra
scoped embedded_notation:max (priority := high) "scopedZero" : leftApplication => Term.bvar 0
end Extra

open scoped Extra in
example : (⟦ scopedZero ⟧ : Term String) = Term.bvar 0 := rfl

section
variable (t : Term String)
local embedded_notation:max "localTerm" : leftApplication => t
example : ⟦ localTerm ⟧ = t := rfl
end

end Attributes

public section CombinatorTests

def ignoredOptional (n : Nat) := n
def ignoredPositioned (n : Nat) := n
def spaced (x y : String) := x ++ y
def discardedOperand (n : Nat) := n

declare_embedded "⟪" probe "⟫"
meta def optionalNumber : Lean.Parser.Parser := Lean.Parser.optional Lean.Parser.numLit
meta def positionedNumber : Lean.Parser.Parser := Lean.Parser.withPosition Lean.Parser.numLit

/-- error: unexpected syntax -/
#guard_msgs (substring := true) in
embedded_notation "ignoreOptional " optionalNumber " then " n:num : probe => ignoredOptional n

/-- error: unexpected syntax -/
#guard_msgs (substring := true) in
embedded_notation "ignorePosition " positionedNumber " then " n:num : probe => ignoredPositioned n

embedded_notation "space " x:str ppSpace y:str : probe => spaced x y
/-- error: Unknown identifier `_ignored` -/
#guard_msgs in
embedded_notation "drop " x:num _ignored:num : probe => discardedOperand x

example : ⟪space "x""y"⟫ = "xy" := rfl

/-- info: ⟪space "x" "y"⟫ : String -/
#guard_msgs in
#check spaced "x" "y"

/-- info: discardedOperand 42 : Nat -/
#guard_msgs in
#check ⟪drop 42 1⟫

end CombinatorTests

public section MixFix

inductive MixfixExpr where
  | atom (value : Nat)
  | neg (body : MixfixExpr)
  | factorial (body : MixfixExpr)
  | add (left right : MixfixExpr)
  | power (left right : MixfixExpr)
  | compare (left right : MixfixExpr)

declare_embedded "⟪" mixfixExpr "⟫ₘ" (antiquotation := "~")

embedded_notation:max n:num : mixfixExpr => MixfixExpr.atom n
embedded_prefix:80 (name := mixfixExprNeg) "- " : mixfixExpr => MixfixExpr.neg
embedded_postfix:90 (name := mixfixExprFactorial) "!" : mixfixExpr => MixfixExpr.factorial
embedded_infixl:60 (name := mixfixExprAdd) " + " : mixfixExpr => MixfixExpr.add
embedded_infixr:70 (name := mixfixExprPower) " ^ " : mixfixExpr => MixfixExpr.power
embedded_infix:40 (name := mixfixExprCompare) " = " : mixfixExpr => MixfixExpr.compare

example : ⟪- 1!⟫ₘ = MixfixExpr.neg (MixfixExpr.factorial (.atom 1)) := rfl

example : ⟪1 + 2 + 3⟫ₘ =
    MixfixExpr.add (MixfixExpr.add (.atom 1) (.atom 2)) (.atom 3) := rfl

example : ⟪1 ^ 2 ^ 3⟫ₘ =
    MixfixExpr.power (.atom 1) (MixfixExpr.power (.atom 2) (.atom 3)) := rfl

example : ⟪1 + 2 ^ 3⟫ₘ =
    MixfixExpr.add (.atom 1) (MixfixExpr.power (.atom 2) (.atom 3)) := rfl

example : ⟪1 = 2⟫ₘ = MixfixExpr.compare (.atom 1) (.atom 2) := rfl

/-- info: ⟪1 + 2⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.add (.atom 1) (.atom 2)

/-- info: ⟪1 + 2 ^ 3⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.add (.atom 1) (MixfixExpr.power (.atom 2) (.atom 3))

/-- info: ⟪1 ^ 2 ^ 3⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.power (.atom 1) (MixfixExpr.power (.atom 2) (.atom 3))

/-- info: ⟪(1 ^ 2) ^ 3⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.power (MixfixExpr.power (.atom 1) (.atom 2)) (.atom 3)

/-- info: ⟪- 1!⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.neg (MixfixExpr.factorial (.atom 1))

/-- info: ⟪1 = 2⟫ₘ : MixfixExpr -/
#guard_msgs in
#check MixfixExpr.compare (.atom 1) (.atom 2)

end MixFix
