module
public import Resonant.RankOne.Chart
public import Resonant.Isolate.Sequence

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {H₀ u₀ r₀ R₀ : ℝ}

lemma abs_near (hx : |x| < r) : ∀ᶠ y in 𝓝 x, |y| ≤ r :=
  continuousAt_id.abs.eventually (Iic_mem_nhds hx)

/-- Extend the construction slightly in both variables before restricting
the representative to the requested rectangle. -/
lemma rectangle (hs : Interval B U ε) (hb : Band B U H₀ i a b r F)
    (hr : r < r₀) (hx : u₀ < R₀)
    (h₀ : ∀ t : ℝ, |t| ≤ r₀ → timeH H₀ t ∈ Ioo 0 ε ∧
      Frame B U (timeH H₀ t) i a b ∧ ∀ x : ℝ, |x| ≤ R₀ → Valid B U i (timeH H₀ t) s x) :
    ∃ W, ∀ t : ℝ, |t| ≤ r → ∀ x : ℝ, |x| ≤ u₀ → GraphPoint B U i H₀ s F W t x := by
  let ρ := (u₀+R₀)/2
  have h₁ : u₀ < ρ := by unfold ρ; linarith
  have h₂ : ρ < R₀ := by unfold ρ; linarith
  let O : Opens ℝ := ⟨interior {h | h ∈ Ioo 0 ε ∧ Frame B U h i a b},isOpen_interior⟩
  have hO : Patch B U i O a b ε :=
    ⟨hs,fun _ h => (interior_subset h).1,fun _ h => (interior_subset h).2⟩
  let S := timeH H₀ '' Icc (-r) r
  let K := S ×ˢ Icc (-ρ) ρ
  have hk : IsCompact K := (isCompact_Icc.image (time_smooth H₀).continuous).prod isCompact_Icc
  have ht (t) (h : |t| ≤ r) : timeH H₀ t ∈ O := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near_h hb.pos hr h] with y hy
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨(h₀ _ ht).1,(h₀ _ ht).2.1⟩
  have hm : MapsTo Prod.fst K O := by
    rintro ⟨_,x⟩ ⟨⟨t,ht',rfl⟩,_⟩
    exact ht _ (abs_le.mpr ht')
  have hg (z) (hz : z ∈ K) : ∀ᶠ y in 𝓝 z, Valid B U i y.1 s y.2 := by
    rcases z with ⟨_,x⟩
    rcases hz with ⟨⟨t,ht',rfl⟩,hx'⟩
    filter_upwards [(continuous_fst.tendsto (timeH H₀ t,x)).eventually
      (near_h hb.pos hr (abs_le.mpr ht')),(continuous_snd.tendsto (timeH H₀ t,x)).eventually
      (abs_near ((abs_le.mpr hx').trans_lt h₂))] with y hy hw
    obtain ⟨u,hu,he⟩ := hy
    rw [← he]
    exact (h₀ _ hu).2.2 _ hw
  obtain ⟨W,hW⟩ := hO.representative hk hm hg
  refine ⟨W,fun t h x h' => ?_⟩
  have hv := (h₀ t (h.trans hr.le)).2.2 x (h'.trans hx.le)
  refine ⟨hO.sectionAt (ht t h),hv,hb.rep _ h,(hb.mode t h).1,hb.joint _ h,
    (hO.joint (ht t h) hv).2,?_⟩
  filter_upwards [abs_near (h'.trans_lt h₁)] with w hw
  exact hW _ ⟨⟨t,abs_le.mp h,rfl⟩,abs_le.mp hw⟩

end Corner.RankOne
