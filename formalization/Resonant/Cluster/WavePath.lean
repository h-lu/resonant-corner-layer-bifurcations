module
public import Resonant.Cluster.ComplexPath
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

lemma source_eq (P : System B k) (s : ℝ) (ζ : ComplexAmp k) :
    P.source s ζ = (s • P.kernel,s⁻¹ • P.drive ζ) := by
  simp only [System.source,Quadratic.input,← Complex.ofReal_inv]
  exact Prod.ext (real_smul_c (Y := OpC B) _ _) (real_smul_c (Y := XC B) _ _)

lemma wave_eq (P : System B k) (s : ℝ) (ζ : ComplexAmp k) :
    P.wave s ζ = s • Quadratic.root (P.source s ζ) := real_smul_c _ _

def atPair (τ : ι → ℝ) (ζ : ι → ComplexAmp k) (i : ι) := (τ i,ζ i)

structure Approach (R : Regime ι) (τ : ι → ℝ) (P : ι → ℝ → System B k)
    (σ : ι → ℝ) (ζ : ι → ComplexAmp k) : Prop where
  paths : Paths R τ P
  scale : Cost R false σ
  recip : Cost R false fun i => (σ i)⁻¹
  nz : ∀ᶠ i in R.l, σ i ≠ 0
  time : Cost R false τ
  amplitude : Cost R false ζ
  lim : Tendsto (fun i => (P i (τ i)).source (σ i) (ζ i)) R.l (𝓝 0)

namespace Approach
variable (C : Approach R τ P₀ σ ζ)
include C

lemma good : ∀ᶠ i in R.l, (P₀ i (τ i)).Good (σ i) (ζ i) :=
  Quadratic.on_input (S := fun i => (σ i : ℂ)) (L := fun i => (P₀ i (τ i)).kernel)
    (b := fun i => (P₀ i (τ i)).drive (ζ i))
    (C.nz.mono fun _ hi => Complex.ofReal_ne_zero.mpr hi) C.lim

lemma variable_path (n : ℕ) : Path R (atPair τ ζ) false n (fun _ z => z.2) :=
  Run.linear (ContinuousLinearMap.snd ℝ ℝ (ComplexAmp k))
    (C.time.prod C.amplitude)

lemma synthesis (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i z => (P₀ i z.1).liftC z.2) :=
  c_apply ((C.paths.liftC n).fst (x := ζ)) (C.variable_path n)

lemma source_path (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i z => (P₀ i z.1).source (σ i) z.2) := by
  simp only [source_eq]
  exact (((C.paths.kernel n).fst (x := ζ)).smul (Run.fixed C.scale)).prod
    (((C.synthesis n).sub (C.paths.force n).bounded.fst).smul (Run.fixed C.recip))

lemma wave (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i z => (P₀ i z.1).wave (σ i) z.2) := by
  simp only [wave_eq]
  exact ((C.source_path n).map (Quadratic.root_local.smooth.restrict_scalars ℝ) C.lim).smul
    (Run.fixed C.scale)

lemma correction (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i z => (P₀ i z.1).zC (σ i) z.2) :=
  (C.wave n).sub (C.synthesis n)

lemma output (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i z => (P₀ i z.1).GC (σ i) z.2) :=
  (c_apply ((C.paths.matrix n).fst (x := ζ)) (C.variable_path n)).add
    (c_apply ((C.paths.extract n).fst (x := ζ))
      ((C.paths.errorC n).bounded.fst.add ((C.wave n).pow 2)))
end Approach


end Corner.Cluster
