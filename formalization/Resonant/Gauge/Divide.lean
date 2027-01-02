module
public import Resonant.Gauge.Layer

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


variable {U : Set (X × ℝ)} {B : X × ℝ → Line} {z : X × ℝ}

lemma line_peel (h : Reg U B) (ho : IsOpen U) (hs : radialStar U) (k : ℕ) :
    EqOn (rd (peel B) k) (peel (rd B k)) U := by
  have hop := ho.preimage (show Continuous (compress (X := X)) from
    continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  have hh : Reg (compress ⁻¹' U) (pd B (0,1) ∘ compress) :=
    pull_reg (h.dir _) (fun _ _ =>
      contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd)) (mapsTo_preimage _ _)
  intro z hz
  rw [peel,avg_rd hh hop ho hs k hz]
  ext s
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact congrArg ((1:ℝ) • ·) (congrFun (h.commute ho (hs ⟨hz,t.2⟩) (0,1) k).symm s)

lemma segment_bound (h : Reg U B) (ho : IsOpen U) (hs : radialStar U) (hz : z ∈ U)
    (hb : ∀ t ∈ unitI,
      ‖iteratedFDeriv ℝ j (fun y => pd (rd B k) (0,1) (compress (y,t)) s) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun y => rd (peel B) k y s) z‖ ≤ C := by
  have he : (fun y => rd (peel B) k y s) =ᶠ[𝓝 z] fun y => peel (rd B k) y s :=
    ((line_peel h ho hs k).eventuallyEq_of_mem (ho.mem_nhds hz)).mono fun _ hh => congrFun hh s
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,peel_jets (h.line k) ho hs hz s j]
  let f (t : ℝ) := iteratedFDeriv ℝ j (fun y => pd (rd B k) (0,1) (compress (y,t)) s) z
  have heq : (∫ t : unitI, f t) = ∫ t in (0:ℝ)..1, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
  change ‖∫ t : unitI, f t‖ ≤ C
  rw [heq]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := f) (C := C) (fun t ht => hb _ (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)))
  simpa using hh


end Corner.Gauge
