module
public import Resonant.ShapeExpansion.Expansion

@[expose] public noncomputable section
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

abbrev Place := ℝ × ℝ × ℝ × ℝ

def logs (ρ h : ℝ) (w : Place) : Place :=
  (Real.log (w.2.1/h),Real.log (w.1/ρ),w.2.2)

def localWave (B : Block v P) (ρ h : ℝ) (n m : ℕ) (y : Plane) :=
  ShapeFrame.waves B (ρ*Real.exp y.2) (h*Real.exp y.1) n m

lemma regular (hr : 0 < ρ) (hh : 0 < h)
    (he : ContDiffAt ℝ ∞ (observe (localWave B ρ h n m)) 0) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Place => ShapeFrame.waves B w.1 w.2.1 n m w.2.2.1 w.2.2.2)
      (ρ,h,z,x) := by
  have hv : ShapeRead.Valid (localWave B ρ h n m) :=
    ⟨he,Eventually.of_forall fun _ => ShapeFrame.chosen_rapid ..⟩
  have hs : ContDiffAt ℝ ∞ (logs ρ h) (ρ,h,z,x) :=
    ((contDiffAt_snd.fst.div_const _).log (div_pos hh hh).ne').prodMk
      (((contDiffAt_fst.div_const _).log (div_pos hr hr).ne').prodMk contDiffAt_snd.snd)
  have ht : logs ρ h (ρ,h,z,x) = (0,0,z,x) := by
    simp [logs,div_self hh.ne',div_self hr.ne']
  have hg : ContDiffAt ℝ ∞ (ShapeRead.joint (localWave B ρ h n m)) (logs ρ h (ρ,h,z,x)) :=
    ht.symm ▸ hv.regular z x
  apply (hg.comp _ hs).congr_of_eventuallyEq
  have hρ : ∀ᶠ w : Place in 𝓝 (ρ,h,z,x), 0 < w.1 :=
    continuousAt_fst.eventually (lt_mem_nhds hr)
  have ht' : ∀ᶠ w : Place in 𝓝 (ρ,h,z,x), 0 < w.2.1 :=
    continuousAt_snd.fst.eventually (lt_mem_nhds hh)
  filter_upwards [hρ,ht'] with w hw hu
  simp only [Function.comp_apply,logs,ShapeRead.joint,localWave,Real.exp_log (div_pos hw hr),
    Real.exp_log (div_pos hu hh),mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hh.ne']

theorem pair (H : Ready B K S γ C ε) (hk : IsCompact I)
    (hi : I ⊆ interior K) (hc : c ≤ γ/16) :
    All B I c (fun ρ h n m =>
      PairFrame v (B.Y ρ) (B.levels ρ) h n m (ShapeFrame.waves B ρ h n m) ∧
      ∀ z x, ContDiffAt ℝ ∞ (fun w : Place => ShapeFrame.waves B w.1 w.2.1 n m
        w.2.2.1 w.2.2.2) (ρ,h,z,x)) := by
  have h₀ := core H hi hc
  have h₁ := h₀.zone (hi.trans interior_subset) H.ground.pos
  have hs := h₀.control hk hi H (ShapeSelect.leading H) _ (JetPull.Near.self ..) 0
  apply all
  filter_upwards [h₁.pair H,h₁.pos H,(regime B I c).pos,hs.reg] with a ha hr hh ht
  exact ⟨ha.1,regular hr hh ht⟩

end Corner.ShapeExpansion
