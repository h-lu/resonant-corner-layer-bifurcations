module
public import Resonant.MeanSpec.Agree

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

def factorR (d : Data N) (D : Set (E N)) (Λ : Refs N) (p : Field N) :=
  Locality.factor (d.mean p) (baseR d D Λ p)
def densR (d : Data N) (D : Set (E N)) (Λ : Refs N) (p : Field N) :=
  Locality.density (d.mean p) (baseR d D Λ p)

lemma signed_sq_on {Ω : Set (E N)} (h₁ : Cost (onSet R T) false (eval Y)) (h₂ : Cost (onSet R T) false (eval W))
    (he : FlatOnSet R (fun _ => T) (fun i => Y i - choice Ω Y W i • W i)) :
    Cost (onSet R T) true (fun p => (eval Y p)^2 - (eval W p)^2) := by
  have hs := RankOne.pull (S := onSet R T) (sign_cost R Ω Y W) (on_fst R T) (fun _ => rfl)
  have h := (flat_iff.mp he).mul (h₁.add (hs.mul h₂))
  refine h.congr ?_
  refine Eventually.of_forall fun p => ?_
  have ht : choice Ω Y W p.1 ^ 2 = 1 := by rw [← sq_abs,choice,sign_abs,one_pow]
  simp only [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (_-_) (_+_),← sq_sub_sq,mul_pow,ht,one_mul]


lemma Trial.factor_cost (H : Trial R v B S D Λ a δ P F) (hT : T ⊆ B.d.closed) :
    Cost (onSet R T) false (eval (fun i => factorR B.d D Λ (P i) (R.h i))) := by
  obtain ⟨h₁,h₂⟩ := H.ref_cost hT
  exact h₂.sub (h₁.mul_left (Cost.const _ (2:ℝ)))

lemma Trial.integrable (H : Trial R v B S D Λ a δ P F) (M : Wave R v B S D Λ a δ P F α Y) :
    ∀ᶠ i in R.l, IntegrableOn (densR B.d D Λ (P i) (R.h i) (Y i)) B.d.Ω := by
  filter_upwards [R.down.eventually (virial H.setup.toSheet),H.picks,M.event] with i hi hp he
  exact density_int (d := B.d.mean (P i)) (H.setup.geom hp) (hi _ hp) he.2.1

variable (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
include H

lemma Aligned.density_match (hb : 0 < b) (hb' : b < B.d.r₀) :
    FlatOnSet R (fun _ => B.d.Ω) (fun i =>
      densR B.d D Λ (P i) (R.h i) (Y i) - densR B.d D Λ (Q i) (R.h i) (W i)) := by
  have ht : B.d.Ω ⊆ B.d.closed := subset_closure
  have h₁ := point_cost ht H.left.read H.left.cost
  have h₂ := point_cost ht H.right.read H.right.cost
  have hs : FlatOnSet R (fun _ => B.d.Ω) (fun i =>
      Y i - choice (band B.d D b) Y W i • W i) := by
    intro K
    filter_upwards [H.inside hb hb' 0 K] with i hi x hx
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hi _ hx
  obtain ⟨h₃,h₄⟩ := H.bridge.core H.left ht
  have hm := (h₄.sub (h₃.mul_left (Cost.const _ (2:ℝ)))).mul h₁
  have he := (signed_sq_on h₁ h₂ hs).mul_left (H.bridge.right.factor_cost ht)
  apply flat_iff.mpr
  refine (hm.add he).congr ?_
  exact Eventually.of_forall fun _ => by
    simp only [eval,densR,Locality.density,factorR,Locality.factor,Pi.sub_apply,drift,refZ,driftR,zR]
    ring


end Corner.MeanSpec
