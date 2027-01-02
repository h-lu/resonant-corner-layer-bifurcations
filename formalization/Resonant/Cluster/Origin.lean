module
public import Resonant.Cluster.SpatialParts
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {j : ℕ} {f₀ g₀ : ι → Y → X B} {V₀ : ι → Y → E k} {A₀ : ι → Y → Frame B k}

lemma Scaled.origin (C : Scaled R τ P₀ δ d) : Approach R τ P₀ (radius R d) (fun _ => 0) := by
  obtain ⟨L,hL⟩ := C.drives.exists
  apply hL.approach
  exact R.pos.mono fun i hi => by rw [norm_zero]; positivity

def quiet (P : ι → ℝ → System B k) (σ : ι → ℝ) (i : ι) (t : ℝ) :
    Quadratic.Input ℂ (XC B) := (σ i • (P i t).kernel,0)

lemma Scaled.quiet_path (C : Scaled R τ P₀ δ d) (n : ℕ) :
    Path R τ false n (quiet P₀ (radius R d)) :=
  ((C.paths.kernel n).smul (Run.fixed (Cost.power R d))).prod (Run.const R τ n 0)

lemma Scaled.wave_zero (C : Scaled R τ P₀ δ d) (n : ℕ) :
    Path R τ true n (fun i t => (P₀ i t).wave (R.h i ^ d) 0) := by
  let σ := radius R d
  let f := fun i t => (P₀ i t).source (σ i) 0
  let g := quiet P₀ σ
  have hf : Path R τ false n f := (C.origin.source_path n).pre
    (σ := τ) (ContinuousLinearMap.inl ℝ ℝ (ComplexAmp k))
  have hg : Path R τ false n g := C.quiet_path n
  have h₀ : Path R τ true n (fun _ _ => (0:OpC B)) := Run.fixed (Cost.zero ..)
  have he : Path R τ true n (fun i t => f i t - g i t) := by
    refine (h₀.prod (((C.paths.force n).neg).smul (Run.fixed (inv_power R d)))).congr ?_
    refine Eventually.of_forall fun i => Eventually.of_forall fun t => ?_
    simp only [f,g,quiet,source_eq,System.drive,map_zero,zero_sub,Prod.mk_sub_mk,sub_self,
      sub_zero,σ,radius]
  have ht : Tendsto (fun i => g i (τ i)) R.l (𝓝 0) :=
    C.kernel.prodMk_nhds tendsto_const_nhds
  have hh := hf.delta hg he (Quadratic.root_local.smooth.restrict_scalars ℝ) C.origin.lim ht
  apply (hh.smul (Run.fixed (Cost.power R d))).congr
  filter_upwards [hg.reg,ht.eventually (eventually_eventually_nhds.mpr Quadratic.root_local.left)]
    with i hi hj
  filter_upwards [hi.continuousAt.eventually hj] with t hh'
  have hv : Quadratic.root (g i t) = 0 := by simpa [g,quiet,Quadratic.square] using hh'
  rw [hv,sub_zero,wave_eq]
  rfl


end Corner.Cluster
