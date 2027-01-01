module
public import Resonant.Cluster.RealizeC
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
structure BasisRep (B : Base N) (T : Frame B k) (s : ℝ) (e : Fin k → Field N) : Prop where
  classical : ∀ j, ClassicalField B.d (e j)
  rep : ∀ j, Realizes B (e j) (put T s (axis j))

structure AtSystem (β : Weight B) (U : Family N) (c : Line) (h : ℝ)
    (u p : X B) (I : Set ℝ) (T : Frame B k) (D : MatrixR k) (a s : ℝ)
    (P₀ : System B k) : Prop where
  selected : Selected β U h u I T D a
  square : s^2 = c h
  nz : s ≠ 0
  reg : ClassicalField B.d (U h)
  base : Realizes B (U h) u
  err : Realizes B (residual B.d U h) p
  eq : P₀ = system β h u T D s p

lemma AtSystem.positive (H : AtSystem β U c h u p I T D a s P₀) : 0 < c h :=
  H.square ▸ sq_pos_of_ne_zero H.nz

lemma AtSystem.project (H : AtSystem β U c h u p I T D a s P₀)
    (hr : P₀.Good r ζ) (he : BasisRep B T s e)
    (hw : RealizesC B φ₁ (P₀.wave r ζ))
    (hf : ClassicalField B.d (fun x => (φ₁ x).re))
    (hg : ClassicalField B.d (fun x => (φ₁ x).im)) :
    ∀ y ∈ B.d.closed,
      (β.field y : ℂ)^2 * ((P B.d h (U h) (fun x => (φ₁ x).re) y : ℂ) +
        Complex.I * (P B.d h (U h) (fun x => (φ₁ x).im) y : ℂ) +
        (residual B.d U h y : ℂ) + (φ₁ y)^2) = complexSynth e (P₀.GC r ζ) y := by
  obtain ⟨h₁,h₂⟩ := system_complex H.selected.gap H.nz H.eq hr
  have hh := H.selected.gap.pos
  have ha := h₁.physical hh H.reg H.base hf hw.re (H.err.add hw.sq.re)
  have hb := h₂.physical hh H.reg H.base hg hw.im hw.sq.im
  have hc := realize_complex he.rep (P₀.GC r ζ)
  intro x hx
  let y : B.d.closed := ⟨x,hx⟩
  have he₁ := (hc.re y).trans ((DFunLike.congr_fun (RealForm.re_extend ..) y).trans
    (ha y).symm)
  have he₂ := (hc.im y).trans ((DFunLike.congr_fun (RealForm.im_extend ..) y).trans
    (hb y).symm)
  dsimp only at he₁ he₂
  change _ = complexSynth e (P₀.GC r ζ) y
  apply Complex.ext
  · rw [he₁]
    simp only [Tphys,Pi.add_apply,sq,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,y]
    ring
  · rw [he₂]
    simp only [Tphys,sq,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,y]
    ring


end Corner.Cluster
