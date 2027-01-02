module
public import Resonant.FlatForm.Slot

@[expose] public noncomputable section
namespace Corner.FlatForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}


def core (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) (hg : rapidWave g) : ℂ :=
  ⟪Meridian.lift S hf,central S M h (Meridian.lift S hg)⟫_ℂ / (period:ℂ)

lemma diff_eq (hd : Valid M h) (hs : S.L.potential = v.lower) (hf : rapidWave f) (hg : rapidWave g) :
    cylinderForm v M h 0 f g - core S M h hf hg =
      ⟪Meridian.lift S hf,patch S M h (Meridian.lift S hg)⟫_ℂ / (period:ℂ) := by
  rw [cylinderForm,← mul_div_cancel_left₀ (jetForm _ _ _ _ _ _) period_ne,
    hd.form hs _ (lifted _ hf) (lifted _ hg),core,operator,plus_pair,add_apply,inner_add_right]
  simp [add_div]

lemma sum_axes {φ : Axis → Axis → ℂ} (hφ : ∀ i j, ‖φ i j‖ ≤ c) :
    ‖∑ i, ∑ j, φ i j‖ ≤ 9*c := by
  refine (norm_sum_le ..).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (norm_sum_le ..).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hφ i j)))
  refine hh.trans_eq ?_
  simp [Axis]
  ring

lemma Control.bound (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hc : Control S M h c) (hf : rapidWave f) (hg : rapidWave g) :
    ‖cylinderForm v M h 0 f g - core S M h hf hg‖ ≤
      9*c * Trial.size h f * Trial.size h g := by
  rw [diff_eq hd hs,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Meridian.positive,
    div_le_iff₀ Meridian.positive]
  simp only [patch,sum_apply,inner_sum]
  exact (sum_axes (hc.entry_le hd hf hg)).trans_eq (by ring)


end Corner.FlatForm
