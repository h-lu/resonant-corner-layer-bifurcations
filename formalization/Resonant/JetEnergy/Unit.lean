module
public import Resonant.JetEnergy.Center

@[expose] public noncomputable section
namespace Corner.JetEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy

namespace FamilyBounds

variable (H : FamilyBounds R β U c S₀ A₁)
include H

lemma pull {κ : Type} {R' : Regime κ} {π : κ → ι}
    (ht : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) :
    FamilyBounds R' β U c (S₀ ∘ π) (A₁ ∘ π) := by
  refine ⟨?_,RankOne.pull (σ := π) H.zero ht he,RankOne.pull (σ := π) H.frame ht he,RankOne.pull (σ := π) H.inv ht he,
    RankOne.pull (σ := π) H.error ht he,?_⟩
  · filter_upwards [ht.eventually H.present] with i hi
    rw [he]
    exact hi
  · simpa only [he] using RankOne.pull (σ := π) H.weight ht he

theorem uniform (K : ℝ) :
    ∀ᶠ i in R.l, ∀ ξ : E k, ‖ξ‖ ≤ 1 → ∀ n ≤ 4,
      |physicalCoeff B.d U β.field c (R.h i) (A₁ i).chart ξ n -
        coeff ((A₁ i).sys 0) (c (R.h i)) ξ n| ≤ R.h i ^ K := by
  let A := fun _ : ι => {x : E k | ‖x‖ ≤ 1}
  let R' := RankOne.across R A
  have hi : Cost R' false Prod.snd := Cost.of_le (Rate.const R' zero_le_one)
    (RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hx => hx))
  have hg := H.pull (R' := R') (RankOne.range_fst R A) (fun _ => rfl)
  have h : ∀ᶠ i in R'.l, ∀ n ≤ 4,
      |physicalCoeff B.d U β.field c (R.h i.1) (A₁ i.1).chart i.2 n -
        coeff ((A₁ i.1).sys 0) (c (R.h i.1)) i.2 n| ≤ R.h i.1 ^ K := by
    refine (eventually_all_finite (finite_Iic (4:ℕ))).mpr (fun n hn => ?_)
    exact (hg.expansion hi (n := n) hn K).mono fun _ h => by rw [← Real.norm_eq_abs]; exact h
  exact RankOne.over_iff.mp h

end FamilyBounds

theorem obtain_charts (E₀ : Setting β U c) (hr : 0 < r)
    (hs : ∀ᶠ i in R.l, Static β U c (R.h i) (radius R a i) r (S₀ i) k) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ L₀ : ℝ in atTop, ∃ A : ι → ChartData B k,
      FamilyBounds R β U c S₀ A ∧
      ∀ᶠ i in R.l, ClusterSlice B.d U β.field c (R.h i) (R.h i) 0 L L₀ (S₀ i) (A i).chart := by
  filter_upwards [(E₀.fixed_windows hr hs).constructed E₀] with L hl
  filter_upwards [hl] with L₀ hl₀
  obtain ⟨P,δ,T,D,d,A,C⟩ := hl₀.exists
  have h := pull C (center R P) (fun _ => rfl)
  exact ⟨A,family h,h.slices.mono fun _ hh => hh.1⟩

end Corner.JetEnergy
