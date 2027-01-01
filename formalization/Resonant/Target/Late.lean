module
public import Resonant.Target.Scales

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

def bound (a J₂ : ℝ) := 1 + |2*a*J₂|

lemma late (hh : Down p.H) (he : 0 < ε)
    (hm : Control.Interval hh q (fun i r => (Ξ i r).m))
    (hs : Responses p d a d₀ J₂ pwr Ξ) (hξ : 0 < ξ) (hk : ξ ≤ 1) :
    ∀ᶠ i in atTop, Local (fun r => (Ξ i r).m) a (p.nu i) ε (bound a J₂) ξ := by
  filter_upwards [motion hm,hs _ hξ,fits hh ε pwr,fits hh ε q] with i hi hj ht hu
  refine ⟨Slope.positive hh i,he,by unfold bound; positivity,hξ,hk,
    hi.restrict (Icc_subset_Icc (neg_le_neg hu) hu),?_,?_⟩
  · have h₁ := Bound.real.mpr hj.2.1
    have h₂ := (Bound.real.mpr (PulsePrep.coords i).2).left (2*a*J₂)
    refine ((h₁.sub h₂).mono ?_).eq fun r => (add_sub_cancel_right _ _).symm
    rw [mul_one]
    exact add_le_add_left hk _
  intro t h
  exact Bound.real.mpr (hj.2.2 _ ((abs_le.mpr h).trans ht))

def FirstError (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (i : ℕ) (z : Code) (r : Controls) :=
  (targetMap p d Ξ a ε i z r).1 - (Ξ i r).m 0 / (p.S i * (Ξ i r).M₃ d 0)

def SecondError (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (i : ℕ) (z : Code) (r : Controls) :=
  (targetMap p d Ξ a ε i z r).2 - deriv (Ξ i r).m 0 / p.nu i + 2*a^2*ε*center z i

lemma center_in (hc : |c| ≤ 1) (hδ : 0 < δ) (hr : 3*δ ≤ h) :
    c*δ ∈ Icc (-h) h := by
  apply abs_le.mp
  rw [abs_mul,abs_of_pos hδ]
  exact (mul_le_of_le_one_left hδ.le hc).trans (by linarith)

lemma row_bound (hh : Down p.H) (z : Code)
    (hl : Local (fun r => (Ξ i r).m) a (p.nu i) ε L ξ)
    (hv : Bound (fun r => ((Ξ i r).M₃ d 0)⁻¹) D)
    (hs : Bound (fun r => (Ξ i r).s (center z i*(ε*p.nu i))) C)
    (hd : Bound (fun r => deriv (Ξ i r).s (center z i*(ε*p.nu i))) K) :
    Bound (FirstError p d Ξ a ε i z)
      (2*((6*speed a L ε*ε + a^2*ε^2*C)*p.nu i^2*((p.S i)⁻¹ * D))) ∧
    Bound (SecondError p d Ξ a ε i z) (12*ξ*ε + a^2*ε^2*K*p.nu i) := by
  have hz := Pulse.center_abs z i
  have hw := Pulse.kind_abs z i
  have hR := hv.left (p.S i)⁻¹
  rw [abs_of_pos (inv_pos.mpr (PulsePrep.positive_S hh i))] at hR
  refine ⟨?_,hl.second_row (S := fun r => (Ξ i r).s) hz hw hd⟩
  refine (hl.first_row (S := fun r => (Ξ i r).s) hz hw hs hR).eq fun r => ?_
  rw [← mul_inv,← div_eq_mul_inv,sub_div]
  rfl


end Corner.Target
