module
public import Resonant.Cluster.WaveOn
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
open Crossing Isolate Up
open LogBounds (ref)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {O : Opens Y} {K : Set Y} {α : Y → ℝ} {H : Y → System B k}
    {A₀ : Y → Frame B k} {f₀ g₀ : Y → X B} {ξ₀ : Y → E k} {ζ₀ : Y → ComplexAmp k}

structure RealBasisAt (B : Base N) (H : Y → System B k) (e : Y → Fin k → Field N) (y : Y) : Prop where
  classical : ∀ j, ClassicalField B.d (e y j)
  rep : ∀ j, Realizes B (e y j) ((H y).frame (axis j))
  joint : ∀ j, ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞
    (fun p : Y × E N => e p.1 j p.2) (y,x)

lemma BandOn.representative (C : BandOn β U c ε O α H) (hk : IsCompact K)
    (ho : K ⊆ O) : ∃ e, ∀ y ∈ K, RealBasisAt B H e y := by
  choose F hF using fun j => panel_compact (C.columns · j) hk ho
  refine ⟨fun t j => F j t,fun y hy => ?_⟩
  obtain ⟨_,_,_,_,_,ha⟩ := C.data _ (ho hy)
  refine ⟨fun j => ha.mode_field ?_ (hF j _ hy).1,fun j => (hF j _ hy).1,fun j => (hF j _ hy).2⟩
  intro x hx
  exact ((hF j _ hy).2 x hx).comp (f := fun u => (y,u)) x (contDiffAt_const.prodMk contDiffAt_id)

structure ComplexRepAt (B : Base N) (H : Y → System B k) (r : ℝ) (ζ : Y → ComplexAmp k)
    (Z : Y → E N → ℂ) (y : Y) : Prop where
  full : RealizedC B (Z y) ((H y).zC r (ζ y))
  joint : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry Z) (y,x)

lemma WaveOn.representative (C : WaveOn β U c ε O α H r ζ₀)
    (hk : IsCompact K) (ho : K ⊆ O) :
    ∃ Z, ∀ y ∈ K, ComplexRepAt B H r ζ₀ Z y := by
  obtain ⟨f,hf⟩ := panel_compact (fun n => (C.correction n).1) hk ho
  obtain ⟨g,hg⟩ := panel_compact (fun n => (C.correction n).2) hk ho
  let Z := fun y x => (f y x : ℂ) + Complex.I * (g y x : ℂ)
  refine ⟨Z,fun y hy => ?_⟩
  have hj : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry Z) (y,x) := by
    intro x hx
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hf _ hy).2 x hx)).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hg _ hy).2 x hx)))
  obtain ⟨_,_,_,_,_,ha⟩ := C.data _ (ho hy)
  refine ⟨ha.classicalC (C.reg _ (C.times (ho hy))) (C.valid _ (ho hy)) ?_ ?_,hj⟩
  · exact fun x hx => (hj _ hx).comp (f := fun u => (y,u)) x (contDiffAt_const.prodMk contDiffAt_id)
  · intro x
    simp only [Z,(hf _ hy).1 x,(hg _ hy).1 x,re_apply,im_apply]
    rw [mul_comm,Complex.re_add_im]


end Corner.Cluster
