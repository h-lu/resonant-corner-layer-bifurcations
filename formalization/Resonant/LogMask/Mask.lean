module
public import Resonant.LogMask.Layer

@[expose] public noncomputable section
namespace Corner.LogMask
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}
open LogTail Outside
variable {χ : Line} {T : Collar d} {G : ι → Field N} {W : ι → X B} {δ : ι → ℝ}

lemma signed_coord (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hf : SliceCut d D a b f) : Smooth d.closed (f * T.ρ) := by
  intro x _
  by_cases hx : x ∈ strip d D b
  · obtain ⟨y,hy,t,ht,rfl⟩ := hx
    have hr := RefBuild.atR_mem (T := T) hd (hD.1 hy)
      ((abs_le.mpr ht).trans_lt (hf.stop.trans T.radius))
    exact hf.reg.contDiffAt.mul (RefBuild.coord_smooth T _ hr)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hf.off hx] with z hz
  simp [hz]

structure Mask (R : Regime ι) (B : Base N) (D : Set (E N)) (c : ℝ) (F : ι → Field N) :
    Prop where
  smooth : ∀ i, Smooth B.d.closed (F i)
  bound : ∀ i x, F i x ∈ Icc (0:ℝ) 1
  jets : ∀ n, Jets R false n (fun i => Away.trace B (F i))
  on : ∀ᶠ i in R.l, ∀ x ∈ strip B.d D (c/4 * R.h i * Rlog (R.h i)), F i x = 1
  support : ∀ᶠ i in R.l, tsupport (F i) ⊆ strip B.d D (c * R.h i * Rlog (R.h i))

lemma mask (R : Regime ι) (hD : Label B.d D) (hc : 0 < c) :
    ∃ F, Mask R B D c F := by
  obtain ⟨χ,hχ⟩ := RefBuild.gate_exists (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨T⟩ := Outside.collar B.ok
  obtain ⟨b,hb,hb'⟩ := exists_between B.ok.tube.1
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := Locality.cut B.ok hD ha ha' hb'
  have hs := signed_coord B.ok hD T hf
  have ht : Smooth B.d.closed (1-f) := fun _ _ => contDiffAt_const.sub hf.reg.contDiffAt
  let r (i : ι) := (c/2) * R.h i * Rlog (R.h i)
  have hr : ∀ᶠ i in R.l, 0 < r i :=
    (R.pos.and (R.down.eventually Strip.log_pos)).mono fun _ hi =>
      mul_pos (mul_pos (half_pos hc) hi.1) hi.2
  refine ⟨fun i => gate χ (f*T.ρ) (1-f) (r i),fun i => gate_smooth hχ hs ht _,
    fun i x => gate_bound hχ _ _ _ _,gate_jets hχ hs ht R (c/2),?_,?_⟩
  · filter_upwards [hr,((LogTail.shrink (c/4)).comp R.down).eventually (Iic_mem_nhds ha)]
      with i hi hh x hx
    obtain ⟨h₁,h₂⟩ := hf.small hD T hh hx
    simp only [Function.comp_apply] at h₁ h₂
    apply gate_on hχ hi <;> unfold r <;> linarith
  · filter_upwards [hr,((LogTail.shrink c).comp R.down).eventually (Iic_mem_nhds zero_lt_one)]
      with i hi hh
    apply closure_minimal _ (strip_compact B.ok hD _).isClosed
    intro x hx
    by_contra hn
    apply hx
    apply gate_off hχ hi
    have he : r i = c * R.h i * Rlog (R.h i) / 2 := by unfold r; ring
    rw [he]
    exact hf.large hD T hh hn

end Corner.LogMask
