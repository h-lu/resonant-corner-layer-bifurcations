module
public import Resonant.Inner.Counts

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

def region (w : Windows) (C : ℝ) :=
  {h | ∃ j t, |t| ≤ C*w.δ j ∧ h = timeH (w.H j) t}

lemma to_region (hv : w.valid) {Q : ℝ → Prop}
    (hq : ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j → Q (timeH (w.H j) t)) :
    ∀ᶠ h in (along (region w C)).l, Q h := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hq
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j < n, h < timeH (w.H j) (-(C*w.δ j)) := by
    refine (eventually_all_finite (finite_Iio n)).mpr fun j _ => ?_
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos (hv.1.1 j) (Real.exp_pos _)))
  apply eventually_inf_principal.mpr
  filter_upwards [hsmall] with h hs hh
  obtain ⟨j,t,ht,rfl⟩ := hh
  apply hn j _ t ht
  exact not_lt.mp fun hj => (hs j hj).not_ge
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp ht).1) (hv.1.1 j).le)

lemma from_region (hv : w.valid) {Q : ℝ → Prop}
    (hq : ∀ᶠ h in (along (region w C)).l, Q h) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ C*w.δ j → Q (timeH (w.H j) t) := by
  have h : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ region w C → Q h := eventually_inf_principal.mp hq
  obtain ⟨P,hP⟩ := (short_iff.mp ((clock_down hv.1).eventually h)).exists
  filter_upwards [inner_box hv C P,hP] with j hj ht t h
  exact ht t (h.trans hj) ⟨j,t,h,rfl⟩

def NearLayers (p : Pulses N) (d : Data N) (D : Set (E N)) (W : Refs N)
    (w : Windows) (a : ℝ) (m : ℕ) (θ C : ℝ) :=
  ∀ P : ℝ, ∀ᶠ h in (along (region w C)).l, ∀ r, Box r →
    let e := p.dataAt d r
    ∀ g, Layer e D a m θ h g → SupLE e (g - W e D h) (h ^ P)

lemma near_layers (q : Comparison p d D W b M T) (hv : w.valid) (hJ : StrictMono J)
    (hs : w.H = p.H ∘ J) (he : contained p d D a m θ b M 0) (C : ℝ) :
    NearLayers p d D W w a m θ C := by
  intro P
  apply to_region hv
  filter_upwards [at_inner hv hJ hs C (he.and (q.out P))] with j hj t ht r hr _ g hg
  rw [hs] at hg ⊢
  exact (hj t ht).2 r hr g ((hj t ht).1 r hr g hg)

end Corner.Inner
