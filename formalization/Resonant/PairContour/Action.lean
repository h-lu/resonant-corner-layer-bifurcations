module
public import Resonant.PairContour.Integral

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

open Variation
open scoped Real

def pin (R : Resolution P) (i : ℕ) := (innerSL ℂ (R.basis i)).comp (J S.A)

lemma pin_apply (R : Resolution P) (i : ℕ) (u : graph S.A) :
    pin R i u = ⟪R.basis i,J S.A u⟫_ℂ := rfl

lemma vector (R : Resolution P) (i j : ℕ) :
    pin R i (R.vec j) = if i = j then 1 else 0 := by
  rw [pin_apply,R.image]
  split_ifs with h
  · subst j
    rw [inner_self_eq_norm_sq_to_K,R.basis.orthonormal.1,RCLike.ofReal_one,one_pow]
  exact R.basis.orthonormal.2 h

lemma residue (ho : Off R a r) (hr : 0 < r) (u : graph S.A) (i : ℕ) (θ : ℝ) :
    pin R i (sector P.T a r u θ) =
      point r θ * (point r θ - ((R.val i:ℂ) - a))⁻¹ * pin R i u := by
  let z := (a:ℂ) + point r θ
  let w := (form P.T z).inverse (Meridian.base S u)
  have he : form P.T z w = Meridian.base S u := ((ho.inv hr θ).inverse_apply_eq.mp rfl).symm
  have hc : (↑(R.val i) - z) * pin R i w = pin R i u := by
    rw [pin_apply,← left,he]
    change ⟪R.vec i,dual S (J S.A u)⟫_ℂ = _
    rw [dual_pair,R.image,pin_apply]
  have hn : (R.val i:ℂ) - z ≠ 0 := sub_ne_zero.mpr (ho.avoids hr θ i)
  have he' : point r θ - ((R.val i:ℂ) - a) = -((R.val i:ℂ) - z) := by unfold z; ring
  change pin R i ((-point r θ) • w) = _
  rw [map_smul,smul_eq_mul,he',← hc,inv_neg]
  field_simp

lemma formula (ho : Off R a r) (hr : 0 < r) (u : graph S.A) (i : ℕ) :
    pin R i (select P.T a r u) = if |R.val i - a| < r then pin R i u else 0 := by
  have he : pin R i (∫ θ in angles, sector P.T a r u θ) =
      ∫ θ in angles, pin R i (sector P.T a r u θ) :=
    ((pin R i).integral_comp_comm (integrable ho hr u)).symm
  have hs := scalar (z := ↑(R.val i) - a) hr (by rw [dist]; exact ho i)
  rw [dist] at hs
  rw [select,map_smul,smul_eq_mul,he]
  simp_rw [residue ho hr u i]
  rw [integral_mul_const,← mul_assoc,hs]
  split_ifs <;> simp

lemma fix (ho : Off R a r) (hr : 0 < r) (hi : |R.val i - a| < r) :
    select P.T a r (R.vec i) = R.vec i := by
  apply eq R
  intro j
  change pin R j _ = pin R j _
  rw [formula ho hr,vector]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left hi]
  rw [ite_eq_right hj,ite_self]

def IsPair (R : Resolution P) (a r : ℝ) (i j : ℕ) :=
  ∀ k, |R.val k - a| < r ↔ k = i ∨ k = j

lemma pair (ho : Off R a r) (hr : 0 < r) (hij : i ≠ j) (hd : IsPair R a r i j)
    (u : graph S.A) :
    select P.T a r u = pin R i u • R.vec i + pin R j u • R.vec j := by
  apply eq R
  intro k
  change pin R k _ = pin R k _
  rw [formula ho hr,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,vector,vector]
  simp only [hd k]
  by_cases hi : k = i
  · subst k
    simp [hij]
  by_cases hj : k = j
  · subst k
    simp [hi]
  simp [hi,hj]

end Corner.PairContour
