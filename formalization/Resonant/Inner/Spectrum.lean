module
public import Resonant.Inner.Envelope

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

lemma pair_jets (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y p)
    {r s : Controls} (h₁ : Box r) (h₂ : Box s) :
    CommonLowerJets (p.dataAt d r) (p.dataAt d s) D := by
  have h := common_jets hd hl hne hr hf h₁
  have h' := common_jets hd hl hne hr hf h₂
  exact ⟨hne,h.2.2.1,h'.2.2.1,fun _ _ _ => rfl,fun y hy j =>
    (h.2.2.2.2 y hy j).symm.trans (h'.2.2.2.2 y hy j)⟩

theorem spectra (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y p)
    (hw : UniformLocalSpectrum (cubeData p d) W W)
    (hv : w.valid) (hu : ∀ z, Box (u z)) (hn : NearLayers p d D W w a m θ C) :
    InnerSpectra d D w (meanMap p d u) a m θ C := by
  obtain ⟨c,hc,_,_,_,_,hw⟩ := hw
  obtain ⟨δ,hδ,he⟩ := envelope hn
  refine ⟨c,hc,fun K hk => ?_⟩
  obtain ⟨b,hb,h⟩ := hw δ hδ 1 one_pos 0 K hk
  refine ⟨b,hb,from_region hv (C := C) (Q := fun h => ∀ z z' g g',
    Layer (p.dataAt d (u z)) D a m θ h g →
    Layer (p.dataAt d (u z')) D a m θ h g' →
    LowClose (p.dataAt d (u z)) (p.dataAt d (u z')) h g g' c (b * h^K)) ?_⟩
  filter_upwards [he,(along (region w C)).down.eventually h] with h ht h' z z' g g' hg hg'
  exact (h' _ ⟨_,hu z,rfl⟩ _ ⟨_,hu z',rfl⟩ D (pair_jets hd hl hne hr hf (hu z) (hu z'))
    _ _ (ht _ (hu z) g hg) (ht _ (hu z') g' hg')).1

end Corner.Inner
