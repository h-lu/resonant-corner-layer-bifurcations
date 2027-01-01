module
public import Resonant.Slope.Transfer

@[expose] public noncomputable section
namespace Corner.Slope
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside Locality Away
variable {b c : ℝ} {S : Set (Data N)}

def Estimate (d : Data N) (r C : ℝ) :=
  ∀ f, Smooth d.closed f → ∀ b c, 0 < b → 0 < c →
    SupLE d f b → SpatialBound d.closed f 1 c → SpatialBound d.closed f 2 c →
    ∀ x ∈ d.closed, ‖fderiv ℝ f x‖ ≤ C*(b/r + r*c)

lemma along (M : Motion atTop B d P Q) {R : ℕ → ℝ} (hr : Tendsto R atTop (𝓝[>] 0)) :
    ∃ C > 0, ∀ᶠ i in atTop, Estimate (B i) (R i) C := by
  obtain ⟨K,hK,hk⟩ := charts M
  obtain ⟨A,hA,ha⟩ := fixed M.limit
  refine ⟨A*K*(1+(K^2+K)),by positivity,?_⟩
  filter_upwards [hk,hr.eventually ha,hr.eventually self_mem_nhdsWithin]
    with i hi he hr f hf b c hb hc h₀ h₁ h₂ y hy
  change 0 < R i at hr
  have h₃ : SpatialBound d.closed (f ∘ P i) 2 (c*(K^2+K)) := by
    intro x hx
    obtain ⟨hs,ht,_⟩ := (M.coord i).forward _ hx
    have hh := h₁ _ ht
    rw [norm_iteratedFDeriv_one] at hh
    exact second hs (hf _ ht) (hi.1 x hx).1 (hi.1 x hx).2 hh (h₂ _ ht)
  have hh := he _ (moved (M.coord i) hf) _ _ hb (by positivity : 0 < c*(K^2+K))
    (fun _ hx => h₀ _ ((M.coord i).forward _ hx).2.1) h₃ _ ((M.coord i).backward _ hy).2.1
  refine (through (M.coord i) (M.valid i) hf hy).trans
    ((mul_le_mul hh (hi.2 _ hy) (norm_nonneg _) (by positivity)).trans ?_)
  linarith only [show 0 ≤ A*K*(K^2+K)*(b/R i) by positivity,
    show 0 ≤ A*K*(R i*c) by positivity]

lemma uniform (hs : SmoothCompactData S) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ d ∈ S, Estimate d r C := by
  by_contra! hn
  have h (i : ℕ) : ∃ r ∈ Ioo (0:ℝ) ((i:ℝ)+1)⁻¹, ∃ d ∈ S, ¬ Estimate d r (i+1) := by
    obtain ⟨r,⟨d,hd,he⟩,hr⟩ := ((hn (i+1) (by positivity)).and_eventually
      (Ioo_mem_nhdsGT (by positivity : 0 < ((i:ℝ)+1)⁻¹))).exists
    exact ⟨r,hr,d,hd,he⟩
  choose R hr B hb he using h
  have ht : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun i =>
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hu : Tendsto R atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => (hr i).1.le)
      (fun i => (hr i).2.le),Eventually.of_forall fun i => (hr i).1⟩
  obtain ⟨σ,hσ,d,_,P,Q,M⟩ := extract hs hb
  obtain ⟨C,hC,h⟩ := along M (hu.comp hσ.tendsto_atTop)
  obtain ⟨i,hi,hk⟩ := (h.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    hσ.tendsto_atTop).eventually (eventually_ge_atTop C))).exists
  apply he (σ i)
  intro f hf b c hb hc h₀ h₁ h₂ x hx
  have hp := (hr (σ i)).1
  exact (hi _ hf _ _ hb hc h₀ h₁ h₂ x hx).trans (mul_le_mul_of_nonneg_right
    ((show C ≤ σ i from hk).trans (le_add_of_nonneg_right zero_le_one))
    (add_nonneg (div_nonneg hb.le hp.le) (mul_nonneg hp.le hc.le)))

end Corner.Slope
