module

public import SixPartyHolographicCutBellExtraction.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

namespace Matboy

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem low_hit (f : Bool → R) :
    ∃ b, low f = f b := by
  rcases le_total (f false) (f true) with h | h
  · exact ⟨false, min_eq_left h⟩
  · exact ⟨true, min_eq_right h⟩

theorem low_le (f : Bool → R) (b : Bool) :
    low f ≤ f b := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem Net.union {ι : Type} {f : (ι → Bool) → R} (hf : Net f) :
    ∀ x y : ι → Bool, f (fun i => x i || y i) ≤ f x + f y := by
  induction hf with
  | edge s t w hw =>
    intro x y
    change sep (x s || y s) (x t || y t) w ≤
      sep (x s) (x t) w + sep (y s) (y t) w
    cases x s <;> cases y s <;> cases x t <;> cases y t <;>
      simp [sep] <;> linarith
  | add _ _ ih jh =>
    intro x y
    linarith only [ih x y, jh x y]
  | @hide ι f _ ih =>
    intro x y
    obtain ⟨i, hi⟩ := low_hit (fun i => f (put x i))
    obtain ⟨j, hj⟩ := low_hit (fun j => f (put y j))
    have he : (fun k => put x i k || put y j k) =
        put (fun k => x k || y k) (i || j) := by
      funext k
      cases k <;> rfl
    have h := ih (put x i) (put y j)
    rw [he] at h
    change low (fun k => f (put (fun a => x a || y a) k)) ≤
      low (fun k => f (put x k)) + low (fun k => f (put y k))
    rw [hi, hj]
    exact (low_le _ (i || j)).trans h

theorem sharp {S : X → R} {d : R} (h : Cert S d) :
    mi S = 2 * d ∧
    (∀ e : R, Resid S e → e ≤ d) ∧
    (∀ c : (X → R) →ₗ[R] R,
      (∀ U : X → R, Net U → 0 ≤ c U) →
      0 < mi S → 0 < c (bell R) → 0 < c S) := by
  have lower (e : R) (he : Resid S e) : 2 * e ≤ mi S := by
    obtain ⟨U, hU, hE⟩ := he
    have hu : U AB ≤ U A + U B := hU.union A B
    unfold mi
    rw [hE A, hE B, hE AB]
    change 2 * e ≤ U A + e + (U B + e) - (U AB + 0)
    linarith
  refine ⟨le_antisymm h.upper (lower d h.rest), ?_, ?_⟩
  · intro e he
    linarith only [h.upper, lower e he]
  · intro c valid hi hb
    obtain ⟨U, hU, hE⟩ := h.rest
    have hs : S = U + d • bell R := by
      funext x
      change S x = U x + d * sep (x 0) (x 1) 1
      rw [hE x]
      by_cases hx : x 0 = x 1 <;> simp [sep, hx]
    have hd : 0 < d := by linarith only [hi, h.upper]
    rw [hs, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (valid U hU) (mul_pos hd hb)

theorem Cert.add {S U : X → R} {d e : R}
    (h : Cert S d) (k : Cert U e) :
    Cert (fun x => S x + U x) (d + e) := by
  refine ⟨Net.add h.graph k.graph, add_nonneg h.nn k.nn, ?_, ?_⟩
  · have h₁ := h.upper
    have h₂ := k.upper
    unfold mi at h₁ h₂
    change S A + U A + (S B + U B) - (S AB + U AB) ≤ 2 * (d + e)
    linarith only [h₁, h₂]
  · obtain ⟨F, hF, hf⟩ := h.rest
    obtain ⟨G, hG, hg⟩ := k.rest
    refine ⟨fun x => F x + G x, Net.add hF hG, ?_⟩
    intro x
    change S x + U x = F x + G x + sep (x 0) (x 1) (d + e)
    rw [hf x, hg x]
    by_cases hx : x 0 = x 1 <;> simp [sep, hx] <;> ring

theorem direct (p : R) (hp : 0 ≤ p) :
    Cert (fun x : X => sep (x 0) (x 1) p) p := by
  refine ⟨Net.edge (0 : T) 1 p hp, hp, ?_, ?_⟩
  · change p + p - 0 ≤ 2 * p
    linarith
  · refine ⟨_, Net.edge (0 : T) 1 (0 : R) le_rfl, ?_⟩
    intro x
    simp [sep]

theorem shift {a b c d z : R}
    (ha : a = c + z) (hb : b = d + z ∨ (a ≤ b ∧ c ≤ d)) :
    min a b = min c d + z := by
  rcases hb with h | ⟨h, k⟩
  · rcases le_total c d with h₁ | h₁
    · have h₂ : a ≤ b := by linarith only [ha, h, h₁]
      rw [min_eq_left h₂, min_eq_left h₁, ha]
    · have h₂ : b ≤ a := by linarith only [ha, h, h₁]
      rw [min_eq_right h₂, min_eq_right h₁, h]
  · rw [min_eq_left h, min_eq_left k, ha]

theorem bothShift {a b c d z : R}
    (ha : a = c + z) (hb : b = d + z) :
    min a b = min c d + z :=
  shift ha (Or.inl hb)

theorem arrange (f : Bool → Bool → R) (b : Bool) :
    box f = min (min (f b b) (f (!b) (!b)))
      (min (f b (!b)) (f (!b) b)) := by
  have perm (a b c d : R) :
      min (min a b) (min c d) = min (min a d) (min b c) := by
    rw [min_assoc a b (min c d), ← min_assoc b c d,
      min_comm (min b c) d, ← min_assoc a d (min b c)]
  have h := perm (f false false) (f false true)
    (f true false) (f true true)
  cases b
  · exact h
  · rw [min_comm (f false false) (f true true),
        min_comm (f false true) (f true false)] at h
    exact h

theorem flatMasks : Flat A ∧ Flat B ∧ Flat AB := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k h₀ h₁ <;> simp [A, B, AB, h₀, h₁]

theorem Fan.facts {f : X → Bool → R} {u : R} (h : Fan f u) :
    (∀ (ι : Type) (k : T → ι) (i : ι),
      Net (fun x : ι → Bool => f (fun j => x (k j)) (x i))) ∧
    (∀ x i, 0 ≤ f x i ∧ f x i ≤ u) ∧
    (∀ x, Flat x → ∀ i, f x i = sep false i u) := by
  induction h with
  | leaf k ha hb w hw =>
    refine ⟨fun _ j i => Net.edge (j k) i w hw, ?_, ?_⟩
    · intro x i
      by_cases e : x k = i <;> simp [sep, e, hw]
    · intro x hx i
      simp [hx k ha hb]
  | add _ _ ih jh =>
    refine ⟨fun ι k i => Net.add (ih.1 ι k i) (jh.1 ι k i), ?_, ?_⟩
    · intro x i
      exact ⟨add_nonneg (ih.2.1 x i).1 (jh.2.1 x i).1,
        add_le_add (ih.2.1 x i).2 (jh.2.1 x i).2⟩
    · intro x hx i
      simp only [ih.2.2 x hx i, jh.2.2 x hx i]
      cases i <;> simp [sep]

theorem hub {f : X → Bool → R} {u : R} (hf : Fan f u)
    (p q : R) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Cert (star p q f) (max 0 (min p (min q ((p + q - u) / 2)))) := by
  obtain ⟨ng, bf, sf⟩ := hf.facts
  let d := max 0 (min p (min q ((p + q - u) / 2)))
  change Cert (star p q f) d
  have graph (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Net (star a b f) :=
    Net.hide (Net.add
      (Net.add (Net.edge (some (0 : T)) none a ha)
        (Net.edge (some (1 : T)) none b hb))
      (ng (Option T) some none))
  have hd : 0 ≤ d := le_max_left _ _
  have dp : d ≤ p := max_le hp (min_le_left _ _)
  have dq : d ≤ q :=
    max_le hq ((min_le_right _ _).trans (min_le_left _ _))
  have slack : d = 0 ∨ u ≤ p + q - 2 * d := by
    rcases le_total ((p + q - u) / 2) 0 with h | h
    · exact Or.inl (max_eq_left
        (((min_le_right _ _).trans (min_le_right _ _)).trans h))
    · have h' : d ≤ (p + q - u) / 2 :=
        max_le h ((min_le_right _ _).trans (min_le_right _ _))
      right
      linarith
  refine ⟨graph p q hp hq, hd, ?_,
    ⟨_, graph (p-d) (q-d) (sub_nonneg.mpr dp) (sub_nonneg.mpr dq), ?_⟩⟩
  · unfold mi
    simp only [star, low, sf A flatMasks.1, sf B flatMasks.2.1,
      sf AB flatMasks.2.2]
    change min (p+0+0) (0+q+u) + min (0+q+0) (p+0+u) -
      min (p+q+0) (0+0+u) ≤ 2*d
    simp only [zero_add, add_zero]
    have a : min p (q+u) ≤ p := min_le_left _ _
    have b : min p (q+u) ≤ q+u := min_le_right _ _
    have c : min q (p+u) ≤ q := min_le_left _ _
    have e : min q (p+u) ≤ p+u := min_le_right _ _
    rcases le_total u (p+q) with h | h
    · rw [min_eq_right h]
      have h' : min p (min q ((p+q-u)/2)) ≤ d := le_max_right _ _
      rw [min_le_iff, min_le_iff] at h'
      rcases h' with h' | h' | h' <;> linarith
    · rw [min_eq_left h]
      linarith
  · intro x
    rcases slack with he | he
    · rw [he]
      simp [sep]
    obtain ⟨a, b⟩ := bf x false
    obtain ⟨c, e⟩ := bf x true
    unfold star low
    cases x 0 <;> cases x 1 <;> simp [sep]
    · calc
        _ = f x false := min_eq_left (by linarith)
        _ = _ := (min_eq_left (by linarith)).symm
    · apply bothShift <;> ring
    · apply bothShift <;> ring
    · calc
        _ = f x true := min_eq_right (by linarith)
        _ = _ := (min_eq_right (by linarith)).symm

theorem pathCert {f g : X → Bool → R} {u v : R}
    (hf : Fan f u) (hg : Fan g v) (p r q d : R)
    (hd : 0 ≤ d) (hp : d ≤ p) (hr : d ≤ r) (hq : d ≤ q)
    (h₀ : u+v+2*d ≤ p+q) (h₁ : u+2*d ≤ p+r) (h₂ : v+2*d ≤ q+r)
    (sat : p+q = u+v+2*d ∨ p+r = u+2*d ∨ q+r = v+2*d) :
    Cert (path p r q f g) d := by
  obtain ⟨nf, bf, sf⟩ := hf.facts
  obtain ⟨ng, bg, sg⟩ := hg.facts
  have graph (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      Net (path a b c f g) := by
    let i : Option (Option T) := some none
    let j : Option (Option T) := none
    let k := fun x : T => some (some x)
    have h := Net.add (Net.edge (k 0) i a ha) (Net.edge i j b hb)
    have h' := Net.add h (Net.edge (k 1) j c hc)
    exact Net.hide (Net.hide
      (Net.add (Net.add h' (nf _ k i)) (ng _ k j)))
  refine ⟨graph p r q (hd.trans hp) (hd.trans hr) (hd.trans hq), hd, ?_,
    ⟨path (p-d) (r-d) (q-d) f g,
      graph (p-d) (r-d) (q-d) (sub_nonneg.mpr hp)
        (sub_nonneg.mpr hr) (sub_nonneg.mpr hq), ?_⟩⟩
  · have ha : path p r q f g A ≤ min p (r+u) := by
      simp only [path, box, low, sf A flatMasks.1, sg A flatMasks.1]
      apply le_min
      · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
        change p + 0 + 0 + 0 + 0 ≤ p
        simp
      · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        change 0 + r + 0 + u + 0 ≤ r + u
        simp
    have hb : path p r q f g B ≤ min q (r+v) := by
      simp only [path, box, low, sf B flatMasks.2.1, sg B flatMasks.2.1]
      apply le_min
      · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
        change 0 + 0 + q + 0 + 0 ≤ q
        simp
      · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
        change 0 + r + 0 + 0 + v ≤ r + v
        simp
    have hab : u+v ≤ path p r q f g AB := by
      simp only [path, box, low, sf AB flatMasks.2.2, sg AB flatMasks.2.2]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · change u+v ≤ p+0+q+0+0
        linarith only [h₀, hd]
      · change u+v ≤ p+r+0+0+v
        linarith only [h₁, hd]
      · change u+v ≤ 0+r+q+u+0
        linarith only [h₂, hd]
      · change u+v ≤ 0+0+0+u+v
        simp
    have a := ha.trans (min_le_left _ _)
    have b := ha.trans (min_le_right _ _)
    have c := hb.trans (min_le_left _ _)
    have e := hb.trans (min_le_right _ _)
    unfold mi
    rcases sat with h | h | h <;> linarith only [a, b, c, e, hab, h]
  · intro x
    have a := (bf x (x 0)).2
    have b := (bf x (!(x 0))).1
    have c := (bg x (x 0)).2
    have e := (bg x (!(x 0))).1
    have hn : x 0 ≠ !(x 0) := by cases x 0 <;> decide
    have ho : x 1 = x 0 ∨ x 1 = !(x 0) := by
      cases x 0 <;> cases x 1 <;> decide
    have s₀ (i : Bool) (w : R) : sep i i w = 0 := by
      simp [sep]
    have s₁ (w : R) : sep (x 0) (!(x 0)) w = w := by
      exact if_neg hn
    have s₂ (w : R) : sep (!(x 0)) (x 0) w = w := by
      exact if_neg (Ne.symm hn)
    unfold path
    rw [arrange (R := R) _ (x 0), arrange (R := R) _ (x 0)]
    rw [← min_assoc, ← min_assoc]
    rcases ho with h | h
    · simp only [h, s₀, s₁, s₂]
      apply shift
      · apply shift
        · apply shift
          · ring
          · right
            constructor <;> linarith only [a, b, c, e, h₀, hd]
        · right
          constructor <;> refine (min_le_left _ _).trans ?_ <;>
            linarith only [c, e, h₂, hd]
      · right
        constructor <;> refine (min_le_left _ _).trans ?_ <;>
          refine (min_le_left _ _).trans ?_ <;>
          linarith only [a, b, h₁, hd]
    · simp only [h, s₀, s₁, s₂]
      apply shift
      · apply bothShift
        · apply bothShift <;> ring
        · ring
      · right
        constructor <;> refine (min_le_left _ _).trans ?_ <;>
          refine (min_le_left _ _).trans ?_ <;>
          linarith only [a, b, h₁, hd]

def L (t : R) (x : X) : R :=
  sep (x 2) (x 1) t + sep (x 3) (x 1) t

def M (t : R) (x : X) : R :=
  min (sep (x 2) (x 1) t + sep (x 3) (!(x 1)) t)
      (sep (x 2) (!(x 1)) t + sep (x 3) (x 1) t)

def J (K : Type) [Field K] (x : X) : K :=
  sep (x 4) (x 1) 1 + sep (x 5) (x 1) 1 + sep (x 6) (x 1) 1

def val3 (t p q r v l m z : R) (a b : Bool) : R :=
  min (min (2 * sep a b p + l + z*v)
    (2*(p-sep a b p) + (2*t-l) + 3*q + (3-z)*v))
    (m + (p + 3*r + z*q))

set_option maxHeartbeats 800000 in

theorem reduceK (t p q r v : R)
    (hq : 0 ≤ q) (hv : q ≤ v) (hr : q+v ≤ r+r) (x : X) :
    k23 t p q r v x =
      val3 t p q r v (L t x) (M t x) (J R x) (x 0) (x 1) := by
  have hArm (b c i j : Bool) :
      arm q r v b c i j =
        if i = j then
          (if b = i then sep c b (1:R)*v
           else q + (1-sep c b (1:R))*v)
        else r + sep c b (1:R)*q := by
    cases b <;> cases c <;> cases i <;> cases j <;>
      simp [arm, low, sep, add_comm]
    all_goals
      first
      | linarith
      | (apply min_eq_left; linarith)
      | (apply min_eq_right; linarith)
  have hn : x 1 ≠ !(x 1) := by cases x 1 <;> decide
  have flip (c : Bool) (s : R) :
      sep c (!(x 1)) s = s - sep c (x 1) s := by
    cases c <;> cases x 1 <;> simp [sep]
  unfold k23
  rw [arrange (R := R) _ (x 1)]
  have diag (c : Bool) :
      arm q r v (x 1) c (x 1) (x 1) =
        sep c (x 1) (1:R) * v := by
    rw [hArm, if_pos rfl, if_pos rfl]
  have anti (c : Bool) :
      arm q r v (x 1) c (!(x 1)) (!(x 1)) =
        q + (1 - sep c (x 1) (1:R)) * v := by
    rw [hArm, if_pos rfl, if_neg hn]
  have cross₁ (c : Bool) :
      arm q r v (x 1) c (x 1) (!(x 1)) =
        r + sep c (x 1) (1:R) * q := by
    rw [hArm, if_neg hn]
  have cross₂ (c : Bool) :
      arm q r v (x 1) c (!(x 1)) (x 1) =
        r + sep c (x 1) (1:R) * q := by
    rw [hArm, if_neg (Ne.symm hn)]
  simp only [diag, anti, cross₁, cross₂]
  unfold val3 L M J
  simp only [flip]
  refine congrArg₂ min (congrArg₂ min ?_ ?_) ?_
  · ring
  · ring
  · apply bothShift <;> ring

set_option maxHeartbeats 800000 in

theorem valShift (t l m z : R) (a b : Bool)
    (ht : 8 ≤ t) (hu : l ≤ 2*t) (hc : l ≤ t+m) (hk : t ≤ l+m)
    (hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) :
    val3 t (2*t-1) (t-1) t (t+1) l m z a b =
      val3 t (2*t-1-(t-4)/2) (t-1-(t-4)/3)
        (t-(t-4)/18) (t+1) l m z a b + sep a b (t-4) := by
  unfold val3
  by_cases he : a = b
  · simp only [sep, if_pos he]
    apply shift
    · apply shift
      · ring
      · right
        rcases hz with rfl | rfl | rfl | rfl <;>
          constructor <;> linarith only [ht, hu]
    · right
      rcases hz with rfl | rfl | rfl | rfl <;>
        constructor <;> refine (min_le_left _ _).trans ?_ <;>
        linarith only [ht, hc]
  · simp only [sep, if_neg he]
    apply shift
    · apply bothShift <;> ring
    · rcases hz with rfl | rfl | rfl | rfl
      · right
        constructor <;> refine (min_le_left _ _).trans ?_ <;>
          linarith only [ht, hc]
      · left
        ring
      · right
        constructor <;> refine (min_le_right _ _).trans ?_ <;>
          linarith only [ht, hk]
      · right
        constructor <;> refine (min_le_right _ _).trans ?_ <;>
          linarith only [ht, hk]

set_option maxHeartbeats 800000 in

theorem k23Cert (t : R) (ht : 8 ≤ t) :
    Cert (k23 t (2*t-1) (t-1) t (t+1)) (t-4) := by
  have graph (p q r v : R) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hr : 0 ≤ r) (hv : 0 ≤ v) : Net (k23 t p q r v) := by
    let i : Option (Option T) := some none
    let j : Option (Option T) := none
    let k := fun x : T => some (some x)
    have ha (c : T) : Net (fun x : Option (Option T) → Bool =>
        arm q r v (x (k 1)) (x (k c)) (x i) (x j)) :=
      Net.hide (Net.add
        (Net.add (Net.edge (some (k 1)) none q hq)
          (Net.edge (some (k c)) none v hv))
        (Net.add (Net.edge (some i) none r hr)
          (Net.edge (some j) none r hr)))
    have h₀ := Net.add (Net.edge (k 0) i p hp) (Net.edge (k 0) j p hp)
    have h₁ := Net.add (Net.edge (k 2) i t (by linarith only [ht]))
      (Net.edge (k 3) j t (by linarith only [ht]))
    exact Net.hide (Net.hide (Net.add (Net.add h₀ h₁)
      (Net.add (Net.add (ha 4) (ha 5)) (ha 6))))
  have orig := reduceK t (2*t-1) (t-1) t (t+1)
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  have res := reduceK t (2*t-1-(t-4)/2) (t-1-(t-4)/3)
    (t-(t-4)/18) (t+1)
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  refine ⟨graph (2*t-1) (t-1) t (t+1)
    (by linarith only [ht]) (by linarith only [ht])
    (by linarith only [ht]) (by linarith only [ht]),
    by linarith only [ht], ?_,
    ⟨k23 t (2*t-1-(t-4)/2) (t-1-(t-4)/3) (t-(t-4)/18) (t+1),
      graph (2*t-1-(t-4)/2) (t-1-(t-4)/3) (t-(t-4)/18) (t+1)
        (by linarith only [ht]) (by linarith only [ht])
        (by linarith only [ht]) (by linarith only [ht]), ?_⟩⟩
  · have ha : k23 t (2*t-1) (t-1) t (t+1) A ≤ 2*(2*t-1) := by
      rw [orig A]
      unfold val3
      refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
      change 2*(2*t-1) + (0+0) + (0+0+0)*(t+1) ≤ 2*(2*t-1)
      simp
    have hb : k23 t (2*t-1) (t-1) t (t+1) B ≤ 3*(t-1) := by
      rw [orig B]
      unfold val3
      refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      change 2*((2*t-1)-(2*t-1)) + (2*t-(t+t)) + 3*(t-1) +
        (3-(1+1+1))*(t+1) ≤ 3*(t-1)
      norm_num <;> linarith
    have hab : 5*t+3 ≤ k23 t (2*t-1) (t-1) t (t+1) AB := by
      rw [orig AB]
      unfold val3
      rw [show L t AB = t+t from rfl,
        show M t AB = min (t+0) (0+t) from rfl,
        show J R AB = 1+1+1 from rfl,
        show sep (AB 0) (AB 1) (2*t-1) = 0 from rfl]
      refine le_min (le_min ?_ ?_) ?_ <;>
        norm_num [min_self] <;> linarith only [ht]
    unfold mi
    linarith only [ha, hb, hab]
  · intro x
    rw [orig x, res x]
    have hj : J R x = 0 ∨ J R x = 1 ∨ J R x = 2 ∨ J R x = 3 := by
      unfold J
      cases x 1 <;> cases x 4 <;> cases x 5 <;> cases x 6 <;>
        norm_num [sep]
    have bounds : L t x ≤ 2*t ∧ L t x ≤ t + M t x ∧
        t ≤ L t x + M t x := by
      have h0 : 0 ≤ t+t := by linarith only [ht]
      unfold L M
      cases x 1 <;> cases x 2 <;> cases x 3 <;>
        refine ⟨?_, ?_, ?_⟩ <;>
        simp [sep, min_eq_left h0, min_eq_right h0] <;>
        linarith only [ht]
    obtain ⟨hu, hc, hk⟩ := bounds
    exact valShift t (L t x) (M t x) (J R x) (x 0) (x 1)
      ht hu hc hk hj

theorem W13Cert (t : R) (ht : 8 ≤ t) : Cert (W13 t) (t-4) := by
  have h := hub (Fan.leaf (2 : T) (by decide) (by decide)
    (1 : R) (by norm_num)) 2 0 (by norm_num) le_rfl
  have hz : max 0 (min (2:R) (min 0 ((2+0-1)/2))) = 0 :=
    max_eq_left ((min_le_right _ _).trans (min_le_left _ _))
  rw [hz] at h
  have hs := (k23Cert t ht).add h
  rw [add_zero] at hs
  change Cert (fun x : X =>
    k23 t (2*t-1) (t-1) t (t+1) x +
      star 2 0 (fun y i => sep (y 2) i 1) x) (t-4)
  exact hs

theorem W13_final :
    mi (W13 (8:R)) = 8 ∧
    Resid (W13 (8:R)) 4 ∧
    (∀ e : R, Resid (W13 (8:R)) e → e ≤ 4) ∧
    (∀ c : (X → R) →ₗ[R] R,
      (∀ U : X → R, Net U → 0 ≤ c U) →
      0 < c (bell R) → c (W13 8) ≠ 0) := by
  have h : Cert (W13 (8:R)) 4 := by
    have h' := W13Cert (8:R) le_rfl
    norm_num at h'
    exact h'
  obtain ⟨hm, hmax, hpos⟩ := sharp h
  have hm' : mi (W13 (8:R)) = 8 := by linarith
  refine ⟨hm', h.rest, hmax, ?_⟩
  intro c hc hb
  exact ne_of_gt (hpos c hc (by rw [hm']; norm_num) hb)

end Matboy
