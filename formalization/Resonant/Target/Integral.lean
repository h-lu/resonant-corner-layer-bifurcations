module
public import Resonant.Target.Asymptotic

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

lemma parametric {X : Type} [TopologicalSpace X] {U : Set X} {f : X → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ Icc (-1:ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (-1:ℝ)..1, f x t) U := by
  let g := fun (x : U) (t : ℝ) => f x.val (max (-1) (min t 1))
  have hg : Continuous (Function.uncurry g) := by
    have hp : Continuous (fun z : U × ℝ => (z.1.val,max (-1) (min z.2 1))) := by fun_prop
    exact hf.comp_continuous hp fun z =>
      ⟨z.1.2,le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := g) hg (-1) 1).congr fun x => ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  simp only [g,min_eq_left ht.2,max_eq_right ht.1]

abbrev Inputs := (univ : Set Code) ×ˢ Pulse.cubeSet

def evaluation (M : Controls → Line) (I : Set ℝ) :=
  ContinuousOn (Function.uncurry M) (Pulse.cubeSet ×ˢ I)

lemma center_cont (i : ℕ) : Continuous (fun z : Code => center z i) := by
  unfold center
  fun_prop

lemma kind_cont (i : ℕ) : Continuous (fun z : Code => kind z i) := by
  unfold kind
  fun_prop

lemma width_cont (δ : ℝ) (i : ℕ) :
    Continuous (fun z : Code => Prescription.width δ (kind z i)) := by
  exact continuous_const.mul (((kind_cont i).max continuous_const).sqrt)

lemma average_cont (hδ : 0 < δ) (hroom : 2*δ < h) (i : ℕ)
    (hm : evaluation (fun r => deriv (M r)) (Icc (-h) h)) :
    ContinuousOn (fun z : Code × Controls => average (M z.2) (center z.1 i) (kind z.1 i) δ) Inputs := by
  let y := fun z : (Code × Controls) × ℝ =>
    (z.1.2,center z.1.1 i*δ + z.2*Prescription.width δ (kind z.1.1 i))
  have hy : Continuous y := continuous_fst.snd.prodMk
    ((((center_cont i).comp continuous_fst.fst).mul continuous_const).add
      (continuous_snd.mul ((width_cont δ i).comp continuous_fst.fst)))
  have he : MapsTo y (Inputs ×ˢ Icc (-1:ℝ) 1) (Pulse.cubeSet ×ˢ Icc (-h) h) := by
    intro z hz
    have hw : Schedule h (center z.1.1 i) (kind z.1.1 i) δ :=
      ⟨Pulse.center_abs ..,Pulse.kind_abs ..,hδ,hroom⟩
    exact ⟨hz.1.2,abs_le.mp (hw.inside hz.2).le⟩
  unfold average
  refine ContinuousOn.div_const (parametric ?_) 2
  exact ContinuousOn.comp hm hy.continuousOn he


end Corner.Target
