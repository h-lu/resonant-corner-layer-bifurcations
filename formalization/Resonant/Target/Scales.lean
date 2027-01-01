module
public import Resonant.Target.Rows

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

lemma negligible {g : ℕ → ℝ} (hh : Down p.H)
    (hg : Poly p.H (fun i _ => g i)) (hξ : 0 < ξ) :
    ∀ᶠ i in atTop, g i * p.nu i ≤ ξ := by
  have hm := ((Minimum.nu_small hh).mul hg hh).vanish hh
  filter_upwards [hm _ hξ] with i hi
  exact (Real.le_norm_self _).trans (hi 0 (by intro i; simp)).1

lemma fits (hh : Down p.H) (ε q : ℝ) :
    ∀ᶠ i in atTop, 3*(ε*p.nu i) ≤ p.H i^q := by
  have hw := ((Rate.fixed p.H (3*ε)).poly).mul (Rate.power hh (-q)).poly hh
  filter_upwards [negligible hh hw one_pos] with i hi
  rw [Real.rpow_neg (hh.1 i).le] at hi
  have hp := Real.rpow_pos_of_pos (hh.1 i) q
  field_simp at hi
  linarith

lemma power (hh : Down H) (C : ℝ) : Poly H (fun i _ => C*H i^(-C)) :=
  (Rate.fixed H C).poly.mul (Rate.power hh (-C)).poly hh

lemma lower_order (hh : Down p.H) (a L ε C D K : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ i in atTop,
      2*((6*speed a L ε*ε + a^2*ε^2*(C*p.H i^(-C))) * p.nu i^2 *
        ((p.S i)⁻¹ * (D*p.H i^(-D)))) ≤ ξ ∧
      a^2*ε^2*(K*p.H i^(-K))*p.nu i ≤ ξ := by
  have hs := fun c : ℝ => (Rate.fixed p.H c).poly
  have hu := (hs 2).mul (((hs (6*speed a L ε*ε)).add
    ((hs (a^2*ε^2)).mul (power hh C) hh) hh).mul
      ((Rate.power hh (-p.D₀)).poly.mul (power hh D) hh) hh) hh
  have hv := (hs (a^2*ε^2)).mul (power hh K) hh
  filter_upwards [negligible hh hu hξ,negligible hh hv hξ] with i hi hj
  refine ⟨le_trans (le_of_eq ?_) hi,hj⟩
  have hn := (PulsePrep.positive_S hh i).ne'
  unfold Pulses.nu
  field_simp

lemma uniform_scale (hh : Down H) {F : ℕ → Controls → Line} (hs : Control.Interval hh q F)
    (n : ℕ) : ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ timeBox (H i) q,
      Bound (fun r => iteratedDeriv n (F i r) t) (C*H i^(-C)) := by
  obtain ⟨C,hC,hb⟩ := hs.first n
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with i hi t ht r hr
  constructor
  · obtain ⟨_,_,he⟩ := hi r r hr hr
    simpa only [FiniteMean.move_zero] using (he _ ht).1
  intro u hu
  obtain ⟨v,hv,hk⟩ := hi r u hr hu
  exact ⟨_,hv.1 _ ht,(hk _ ht).2⟩


end Corner.Target
