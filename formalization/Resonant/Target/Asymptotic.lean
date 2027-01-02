module
public import Resonant.Target.Late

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

def ScaleBounds (p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N) (p₀ : ℝ) :=
  ∀ l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (p.H i)^p₀/2 →
    SquareBound (fun r => iteratedDeriv l (Ξ i r).s t) (C*(p.H i)^(-C))

def Asymptotic (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ ε : ℝ) :=
  ∀ η > 0, ∀ᶠ i in atTop, ∀ z,
    let f := targetMap p d Ξ a ε i z
    SquareBound (fun r => (f r).1 - d₀*(r i).1) η ∧
    SquareBound (fun r => (f r).2 + 2*a*J₂*(r i).2 + 2*a^2*ε*center z i) η

variable {p₀ : ℝ}

lemma corrections (hh : Down p.H) (he : 0 < ε)
    (hm : Control.Interval hh q (fun i r => (Ξ i r).m))
    (hs : Responses p d a d₀ J₂ pwr Ξ) (hg : ScaleBounds p Ξ p₀)
    (hv : Poly p.H (fun i r => ((Ξ i r).M₃ d 0)⁻¹)) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ z,
      Bound (FirstError p d Ξ a ε i z) η ∧ Bound (SecondError p d Ξ a ε i z) η := by
  let ξ := min 1 (η/2/(12*ε))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hmul : 12*ξ*ε ≤ η/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*ε)).mp (min_le_right (1:ℝ) (η/2/(12*ε)))
    exact (by unfold ξ; linarith only [h])
  obtain ⟨C,_,hc⟩ := hg 0
  obtain ⟨K,_,hk⟩ := hg 1
  obtain ⟨D,_,hd⟩ := hv.finish hh
  simp only [iteratedDeriv_zero] at hc
  simp only [iteratedDeriv_one] at hk
  filter_upwards [late hh he hm hs hξ (min_le_left ..),hc,hk,hd,fits hh (2*ε) p₀,
    lower_order hh a (bound a J₂) ε C D K (half_pos hη)] with i hl hi hj hv ht he z
  have ht' : 3*(ε*p.nu i) ≤ p.H i^p₀/2 := by linarith only [ht]
  have hz := abs_le.mpr (center_in (Pulse.center_abs z i) hl.positive ht')
  have h := row_bound hh z hl hv (Bound.real.mpr (hi _ hz)) (Bound.real.mpr (hj _ hz))
  exact ⟨h.1.mono (he.1.trans (half_le_self hη.le)),
    h.2.mono ((add_le_add hmul he.2).trans_eq (add_halves η))⟩

theorem asymptotic (hh : Down p.H) (he : 0 < ε)
    (hm : Control.Interval hh q (fun i r => (Ξ i r).m))
    (hs : Responses p d a d₀ J₂ pwr Ξ) (hg : ScaleBounds p Ξ p₀)
    (hv : Poly p.H (fun i r => ((Ξ i r).M₃ d 0)⁻¹)) : Asymptotic p d Ξ a d₀ J₂ ε := by
  intro η hη
  filter_upwards [corrections hh he hm hs hg hv (half_pos hη),hs _ (half_pos hη)]
    with i hi hj z
  obtain ⟨h₁,h₂⟩ := hi z
  obtain ⟨h₃,h₄,_⟩ := hj
  refine ⟨Bound.real.mp ?_,Bound.real.mp ?_⟩
  · rw [← add_halves η]
    exact (h₁.add (Bound.real.mpr h₃)).eq fun r => by unfold FirstError; ring
  · rw [← add_halves η]
    exact (h₂.add (Bound.real.mpr h₄)).eq fun r => by unfold SecondError; ring


end Corner.Target
