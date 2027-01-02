module
public import Resonant.PulsePrep.Tame

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}

lemma flat_mass (hh : Down p.H) (K : ℝ) :
    ∀ᶠ i in atTop, (p.H i)^(3*(p.J+i)) ≤ (p.H i)^K := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [eventually_ge_atTop n,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (hh.1 i) (le_of_lt he)
    (hn.le.trans (by exact_mod_cast (show n ≤ 3*(p.J+i) by omega)))

def Varies (d : Data N) (p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N) :=
  ∀ K > (0:ℝ), ∀ᶠ i in atTop, ∀ r, Box r →
    ContinuousOn ((Ξ i r).ψ 0) d.closed ∧ norm₂ d ((Ξ i r).ψ 0 - p.Ψ i) ≤ (p.H i)^K ∧
    ∀ u, Box u → ∃ w, FieldVariation d d.closed (fun t => (Ξ i (move r u t)).ψ 0) w ∧
      norm₂ d w ≤ (p.H i)^K

lemma varies (hd : Geometry d) (hh : Down p.H) (hf : Freeze v p d D U A₀ γ p₀ Ξ) :
    Varies d p Ξ := by
  intro K hk
  obtain ⟨_,_,hm⟩ := hf.2.2.1
  obtain ⟨C,hC,hv⟩ := hf.2.2.2 0 0 (K+1) (by positivity)
  let R := Real.sqrt (volume.real d.Ω)
  have ht : Tendsto (fun i => C*p.H i*R) atTop (𝓝 0) := by
    simpa using (hh.2.2.const_mul C).mul_const R
  filter_upwards [flat_mass hh K,hm,hv,ht.eventually (gt_mem_nhds zero_lt_one)]
    with i hb hm hv ht r hr
  have hp := hh.1 i
  have he := hm.2 r hr
  have hc := (he.2.2.2.2 0 (by rw [abs_zero]; positivity)).1.2.2.1.1
  refine ⟨Counting.cont hc,he.1.trans hb,fun u hu => ?_⟩
  obtain ⟨_,_,w,hw,hb'⟩ := hv 0 (by simp; positivity) r u hr hu
  simp only [iteratedDeriv_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hw hb'
  refine ⟨w,hw,(volume_bound hd (by positivity) hb').trans ?_⟩
  rw [Real.rpow_add_one hp.ne']
  refine le_trans (b := (p.H i)^K * (C*p.H i*R)) (by unfold R; exact le_of_eq (by ring)) ?_
  exact mul_le_of_le_one_right (by positivity) (le_of_lt ht)


end Corner.PulsePrep
