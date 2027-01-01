module
public import Resonant.PulseLine.Physical

@[expose] public noncomputable section
namespace Corner.PulseLine
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z X₁ : ℝ → X B} {G₁ : ℝ → Field N}

lemma cross {g₀ : X B} (h₁ : Acts h (q + u) z (a • z)) (h₂ : Acts h (q + w) g₀ (b • g₀))
    (hh : 0 < h) :
    (b-a) * pair B g₀ z = (2/h) * pair B g₀ ((w-u)*z) := by
  have he := h₁.shift (h⁻¹ • (w-u))
  rw [smul_inv_smul₀ hh.ne',add_assoc,add_sub_cancel] at he
  have ht := h₂.symm he hh
  rw [smul_mul_assoc,map_smul,smul_apply,smul_eq_mul,map_add,map_smul,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at ht
  rw [div_eq_mul_inv]
  linarith only [ht]

lemma velocity (hh : 0 < h) (hn : pair B (X₁ 0) (X₁ 0) = 1)
    (ht : ∀ᶠ t in 𝓝 (0:ℝ), Acts h (q + Z t) (X₁ t) (μ t • X₁ t))
    (hx : DifferentiableAt ℝ X₁ 0) (hb : DifferentiableAt ℝ μ 0) (hz : HasDerivAt Z w 0) :
    deriv μ 0 = response B h w (X₁ 0) := by
  have he : (fun t => (μ t - μ 0) * pair B (X₁ t) (X₁ 0)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (2/h) * pair B (X₁ t) ((Z t-Z 0)*X₁ 0) :=
    ht.mono fun _ hi => cross ht.self_of_nhds hi hh
  have h₁ := (hb.hasDerivAt.sub_const (μ 0)).mul
    (PulsePrep.general_product (pair B) hx.hasDerivAt (hasDerivAt_const 0 (X₁ 0)))
  have h₂ := (PulsePrep.general_product (pair B) hx.hasDerivAt
    ((hz.sub_const (Z 0)).mul_const (X₁ 0))).const_mul (2/h)
  have h₃ := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  simpa only [RingGap.response,sub_self,zero_mul,hn,mul_one,map_zero,add_zero,zero_add] using h₃

lemma acts (s₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hs : PulseChart.AtTime B p A₀ Ξ i r₀ T 0) :
    let h := p.H i
    let z := vectorAt B Ξ i r₀
    Acts h (sample B (V h) + sample B (W₀ i r₀ h)) z ((Ξ i r₀).b 0 • z) := by
  have hv := (s₀.picked i).2.1.reg
  have hw := at_base s₀.past s₀.terms (center_mem hs.pos) hv r₀
  have hreg := sub_classical hw.field hv.field
  simp only [base,Pi.add_apply,add_sub_cancel_left] at hreg
  have he := sample_acts B hs.pos hw.field (at_zero s₀ hs)
  rw [sample_of (classical_cont (at_zero s₀ hs).1) (show Realizes B _ (vectorAt B Ξ i r₀)
    from hs.vec_real),sample_of (classical_cont hw.field)
      ((read_sample B (classical_cont hv.field)).add (read_sample B (classical_cont hreg)))] at he
  exact he



lemma derivative (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hu : Box r₀) (hw : Box r₁)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), PulseChart.AtTime B p A₀ Ξ i (Corner.move r₀ r₁ t) T 0)
    (hx : DifferentiableAt ℝ (fun t => vectorAt B Ξ i (Corner.move r₀ r₁ t)) 0)
    (hb : DifferentiableAt ℝ (fun t => (Ξ i (Corner.move r₀ r₁ t)).b 0) 0) :
    |deriv (fun t => (Ξ i (Corner.move r₀ r₁ t)).b 0) 0| ≤ precision p i := by
  have h₀ := hs.self_of_nhds
  rw [move_zero] at h₀
  obtain ⟨g,hg,hg'⟩ := test q₀.past q₀.label h₀.pos hu hw
  have hm := at_zero q₀ h₀
  have hr : sample B ((Ξ i r₀).ψ 0) = vectorAt B Ξ i r₀ :=
    sample_of (classical_cont hm.1) h₀.vec_real
  have hn := sample_unit B hm
  rw [hr] at hn
  have he := velocity h₀.pos (by simpa only [move_zero] using! hn)
    (hs.mono fun _ hi => acts q₀ hi) hx hb (PulsePrep.variation B hg)
  rw [he,move_zero,← hr]
  rw [(identify q₀ hu h₀).1] at hm
  exact (q₀.data i hu).2 _ hm _ hg'

lemma square (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (ch : Charts B p A₀ Ξ γ T pwr) :
    ∀ᶠ i in atTop, SquareBound (fun r => (Ξ i r).b 0) (precision p i) := by
  have hh := q₀.built.1
  obtain ⟨_,_,_,hv⟩ := ch.vector hh
  obtain ⟨_,_,_,hb⟩ := Control.at_zero hh (F := fun i r => (Ξ i r).b) ((ch.paths hh).eigen 0)
  filter_upwards [hv,hb,ch.slices hh] with i hx ht hs r hr
  have h₀ := (hs r r hr hr).self_of_nhds
  dsimp only at h₀
  rw [move_zero] at h₀
  refine ⟨(identify q₀ hr h₀).2.1,fun u hu => ?_⟩
  have hb := ((ht r hr).2 u hu).choose_spec.1.differentiableAt
  exact ⟨hb,derivative q₀ hr hu (hs _ _ hr hu) ((hx r hr).2 u hu).choose_spec.1.differentiableAt hb⟩


end Corner.PulseLine
