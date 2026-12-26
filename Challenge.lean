module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

namespace Matboy

abbrev T := Fin 7

abbrev X := T → Bool

def A (i : T) := decide (i = 0)

def B (i : T) := decide (i = 1)

def AB (i : T) := A i || B i

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def sep (a b : Bool) (w : R) : R := if a = b then 0 else w

def bell (K : Type) [Field K] (x : X) : K :=
  sep (x 0) (x 1) 1

def mi (S : X → R) : R := S A + S B - S AB

def put {ι : Type} (x : ι → Bool) (b : Bool) : Option ι → Bool
  | none => b
  | some i => x i

def low (f : Bool → R) : R := min (f false) (f true)

def box (f : Bool → Bool → R) : R := low fun i => low (f i)

inductive Net : {ι : Type} → ((ι → Bool) → R) → Prop where
  | edge {ι : Type} (i j : ι) (w : R) (hw : 0 ≤ w) :
      Net (fun x : ι → Bool => sep (x i) (x j) w)
  | add {ι : Type} {f g : (ι → Bool) → R}
      (hf : Net f) (hg : Net g) :
      Net (fun x => f x + g x)
  | hide {ι : Type} {f : (Option ι → Bool) → R} (hf : Net f) :
      Net (fun x : ι → Bool => low fun b => f (put x b))

def Resid (S : X → R) (d : R) : Prop :=
  ∃ U : X → R, Net U ∧
    ∀ x, S x = U x + sep (x 0) (x 1) d

structure Cert (S : X → R) (d : R) : Prop where
  graph : Net S
  nn : 0 ≤ d
  upper : mi S ≤ 2 * d
  rest : Resid S d

inductive Fan : (X → Bool → R) → R → Prop where
  | leaf (k : T) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (w : R) (hw : 0 ≤ w) :
      Fan (fun x i => sep (x k) i w) w
  | add {f g : X → Bool → R} {u v : R} :
      Fan f u → Fan g v → Fan (fun x i => f x i + g x i) (u + v)

def Flat (x : X) : Prop := ∀ k, k ≠ 0 → k ≠ 1 → x k = false

def star (p q : R) (f : X → Bool → R) (x : X) : R :=
  low fun i => sep (x 0) i p + sep (x 1) i q + f x i

def path (p r q : R) (f g : X → Bool → R) (x : X) : R :=
  box fun i j =>
    sep (x 0) i p + sep i j r + sep (x 1) j q + f x i + g x j

set_option maxHeartbeats 800000 in

def arm (q r v : R) (b c i j : Bool) : R :=
  low fun k => sep b k q + sep c k v + (sep i k r + sep j k r)

def k23 (t p q r v : R) (x : X) : R :=
  box fun i j =>
    sep (x 0) i p + sep (x 0) j p +
      (sep (x 2) i t + sep (x 3) j t) +
      (arm q r v (x 1) (x 4) i j +
       arm q r v (x 1) (x 5) i j +
       arm q r v (x 1) (x 6) i j)

def W13 (t : R) (x : X) : R :=
  k23 t (2*t-1) (t-1) t (t+1) x +
    star 2 0 (fun y i => sep (y 2) i 1) x

theorem W13Cert (t : R) (ht : 8 ≤ t) : Cert (W13 t) (t-4) := by
  sorry

theorem W13_final :
    mi (W13 (8:R)) = 8 ∧
    Resid (W13 (8:R)) 4 ∧
    (∀ e : R, Resid (W13 (8:R)) e → e ≤ 4) ∧
    (∀ c : (X → R) →ₗ[R] R,
      (∀ U : X → R, Net U → 0 ≤ c U) →
      0 < c (bell R) → c (W13 8) ≠ 0) := by
  sorry

end Matboy
