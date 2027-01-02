module
public import Resonant.RankOne.Profile
public import Resonant.RankOne.Smooth
public import Resonant.Isolate.Realize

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


lemma lap_joint (hf : ContDiffAt ℝ ∞ (Function.uncurry U) (h,y)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E N => Lap (U z.1) z.2) (h,y) := by
  have he : (fun z : ℝ × E N => Lap (U z.1) z.2) =ᶠ[𝓝 (h,y)]
      fun z => ∑ j : Fin N, dir (dir (U z.1) j) j z.2 := by
    filter_upwards [(hf.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz
    exact UC.lap (hz.comp (f := fun x => (z.1,x)) z.2 (contDiffAt_const.prodMk contDiffAt_id))
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact ContDiffAt.sum (fun j _ => joint_dir (F := fun h => dir (U h) j) (joint_dir hf j) j)

lemma residual_joint (ht : At B U h) (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (Function.uncurry (residual B.d U)) (h,y) := by
  have hu := ht.smooth y hy
  have hp := (B.ok.mean_smooth _ hy).comp (f := Prod.snd) (h,y) contDiffAt_snd
  have hq := (B.ok.gap_smooth _ hy).comp (f := Prod.snd) (h,y) contDiffAt_snd
  exact ((((contDiffAt_fst.pow 3).neg.mul (lap_joint hu)).add
    ((hu.sub hp).pow 2)).sub (hq.pow 2)).div (contDiffAt_fst.pow 2) (pow_ne_zero _ ht.pos.ne')

lemma res_real (ht : At B U h) : Realizes B (residual B.d U h) (err B U h) :=
  trace_eq _ (fun _ hy => joint_slice (residual_joint ht hy))

lemma err_smooth (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε) :
    ContDiffAt ℝ ∞ (err B U) h :=
  RepresentsFamily.smooth (F := residual B.d U) ((isOpen_Ioo.eventually_mem ht).mono
    fun _ h x => ⟨residual_joint (hs _ h) x.2,res_real (hs _ h) x⟩)

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Y → Operator B}
    {v' e : Y → X B} {l f : Y → ℝ} {y : Y} {m : ℕ∞ω}

lemma wave_smooth (hg : Quadratic.Good s (A y) (drive (A y) (v' y) (e y) (f y)))
    (ha : ContDiffAt ℝ m A y) (hv : ContDiffAt ℝ m v' y)
    (he : ContDiffAt ℝ m e y) (hx : ContDiffAt ℝ m f y) :
    ContDiffAt ℝ m (fun z => wave s (A z) (v' z) (e z) (f z)) y := by
  have hd := (hx.smul hv).sub (ha.clm_apply he)
  have hu : ContDiffAt ℝ m (fun z => Quadratic.input s (A z) (drive (A z) (v' z) (e z) (f z))) y :=
    (scale_smooth contDiffAt_const ha).prodMk (scale_smooth contDiffAt_const hd)
  exact scale_smooth contDiffAt_const ((hg.smooth.of_le le_top).comp y hu)

lemma scalar_smooth {w : Y → X B} (hl : ContDiffAt ℝ m l y) (hv : ContDiffAt ℝ m v' y)
    (he : ContDiffAt ℝ m e y) (hw : ContDiffAt ℝ m w y) (hf : ContDiffAt ℝ m f y) :
    ContDiffAt ℝ m (fun z => scalar (l z) (v' z) (e z) (w z) (f z)) y :=
  (hl.mul hf).add ((post (W := X B →L[ℝ] ℝ) (pair B) hv).clm_apply (he.add (hw.pow 2)))
end

lemma analytic (hg : Valid B U i h s x) :
    ContDiffAt ℝ ω (profile B U i h s) x ∧ ContDiffAt ℝ ω (reducedG B U i h s) x := by
  have hp : ContDiffAt ℝ ω (profile B U i h s) x :=
    wave_smooth (A := fun _ => op B U i h) (v' := fun _ => vector B U i h)
      (e := fun _ => err B U h) (f := id) hg contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_id
  exact ⟨hp,scalar_smooth contDiffAt_const contDiffAt_const contDiffAt_const hp contDiffAt_id⟩

end Corner.RankOne
