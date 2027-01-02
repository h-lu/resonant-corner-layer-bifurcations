module
public import Resonant.FibreInverse.Gain

@[expose] public noncomputable section
namespace Corner.FibreInverse
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)


lemma Bounds.separate (H : Bounds R G β U σ F)
    (hw : ∀ᶠ i in R.l, W i ∈ G.fixed ∧ ‖W i‖ = 1)
    (hp : Cost R true P)
    (he : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i) (P i)) :
    ∀ᶠ _ in R.l, False := by
  obtain ⟨Z,hZ,hz⟩ := H.residual
  obtain ⟨K,hK⟩ := H.rank
  have hc : Cost R false W := Cost.of_le (Rate.const R zero_le_one) (hw.mono fun _ h => h.2.le)
  obtain ⟨Q,hQ,hq⟩ := H.remove hc hp he
  have hs : ∀ᶠ i in R.l, ∃ x : E n, ∃ t : ℝ, max ‖x‖ ‖t‖ = 1 ∧
      R.h i ^ K * ‖embed β (F i x + t • W i)‖ ≤ ‖embed β (Z i x + t • Q i)‖ := by
    filter_upwards [H.data,hK,hz,hw,hq] with i hi hr ht hu hv
    exact combination hi hr ht hu.1 hv
  obtain ⟨ξ,α,hα⟩ := ReverseTransfer.select₂ hs
  have hx : Cost R false ξ :=
    Cost.of_le (Rate.const R zero_le_one) (hα.mono fun _ h => (le_max_left ..).trans h.1.le)
  have ht : Cost R false α :=
    Cost.of_le (Rate.const R zero_le_one) (hα.mono fun _ h => (le_max_right ..).trans h.1.le)
  have hy := gain H.ready ((apply_left hZ hx).add (hQ.smul ht))
    ((hz.and hq).mono fun i h => mix h.1 h.2 (ξ i) (α i)) (hα.mono fun _ h => h.2)
  obtain ⟨h₁,h₂⟩ := H.recover hx ht (H.coords hc hp he) hy
  filter_upwards [hw,hα,h₁ 1,h₂ 1,R.zero.eventually (gt_mem_nhds one_pos)]
    with i hi ha hx' ht' hi'
  rw [norm_smul,hi.2,mul_one] at ht'
  rw [Real.rpow_one] at hx' ht'
  exact (max_lt (hx'.trans_lt hi') (ht'.trans_lt hi')).ne ha.1

lemma Penal.smul (he : Penal β h c u T w p) (t : ℝ) :
    Penal β h c u T (t • w) (t • p) := by
  rw [Penal,map_smul,map_smul,← smul_sub,mul_smul_comm]
  exact Acts.smul he t

lemma Bounds.injective (H : Bounds R G β U σ F) (hd : Decides R) :
    ∀ᶠ i in R.l, ∀ w ∈ G.fixed, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) w 0 → w = 0 := by
  by_contra hh
  have h := (hd _).resolve_left hh
  have h' : ∀ᶠ i in R.l, ∃ w : X B, ∃ _ : Unit, (w ∈ G.fixed ∧ ‖w‖ = 1) ∧
      Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) w 0 := by
    filter_upwards [h] with i hi
    push Not at hi
    obtain ⟨w,hw,he,hn⟩ := hi
    refine ⟨‖w‖⁻¹ • w,(),⟨G.fixed.smul_mem _ hw,?_⟩,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    · simpa only [smul_zero] using he.smul ‖w‖⁻¹
  obtain ⟨w,_,hw⟩ := ReverseTransfer.select₂ h'
  have hf := H.separate (W := w) (hw.mono fun _ h => h.1) (Cost.zero R true)
    (hw.mono fun _ h => h.2)
  exact hh (hf.mono fun _ h => h.elim)

end Corner.FibreInverse
