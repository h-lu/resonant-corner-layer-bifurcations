module
public import Resonant.Cluster.Slice
public import Resonant.Cluster.Physical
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
variable {P₀ : System B k}

lemma system_real (hg : Gap β h u T D 0 a) (hs : s ≠ 0)
    (he : P₀ = system β h u T D s p) (hr : P₀.RealAt r ξ) :
    BlockEq β h u T s (P₀.wR r ξ) (p + P₀.wR r ξ ^ 2) ξ (P₀.GR r ξ) := by
  subst P₀
  rw [hr.output]
  exact hg.project_eq hs hr.fixed

lemma system_complex (hg : Gap β h u T D 0 a) (hs : s ≠ 0)
    (he : P₀ = system β h u T D s p) (hr : P₀.Good r ζ) :
    BlockEq β h u T s ((field B).re (P₀.wave r ζ))
      (p + (field B).re (P₀.wave r ζ ^ 2)) ((amp k).re ζ) ((amp k).re (P₀.GC r ζ)) ∧
    BlockEq β h u T s ((field B).im (P₀.wave r ζ))
      ((field B).im (P₀.wave r ζ ^ 2)) ((amp k).im ζ) ((amp k).im (P₀.GC r ζ)) := by
  subst P₀
  rw [System.re_output,System.im_output]
  exact ⟨hg.project_eq hs hr.real_eq,hg.project_eq hs hr.imag_eq⟩

lemma system_unique (B : Base N) :
    ∃ b > (0:ℝ), ∀ (P : System B k) (r : ℝ), r ≠ 0 → ‖(r:ℂ) • P.kernel‖ < b →
    ∀ (ξ : E k) (w : X B), ‖(r:ℂ)⁻¹ • (field B).up w‖ < b →
      w + P.inv (P.error + w^2) = P.frame ξ → P.wR r ξ = w := by
  obtain ⟨b,hb,he⟩ := Quadratic.uniqueness (𝕜 := ℂ) (A := XC B)
  refine ⟨b,hb,fun P r hr hs ξ w hw hf => ?_⟩
  have ht := he _ (Complex.ofReal_ne_zero.mpr hr) _ hs _ hw _ (P.real_solves hf)
  rw [System.wR,System.wave,ht,RealForm.real]

lemma system_back (hg : Gap β h u T D 0 a) (hs : s ≠ 0)
    (he : P₀ = system β h u T D s p) (hw : Acts h u w (-(p+w^2))) :
    let ξ := take β T s w
    w + P₀.inv (P₀.error + w^2) = P₀.frame ξ ∧
    (P₀.RealAt r ξ → P₀.wR r ξ = w → P₀.GR r ξ = 0) := by
  subst P₀
  have hh := hg.back hs hw
  refine ⟨hh.1,fun hr hx => ?_⟩
  rw [hr.output,hx]
  exact hh.2


end Corner.Cluster
