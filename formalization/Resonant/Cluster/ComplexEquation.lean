module
public import Resonant.Cluster.FullC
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
structure RealizedC (B : Base N) (φ : E N → ℂ) (v : XC B) : Prop where
  rep : RealizesC B φ v
  real : ClassicalField B.d (fun x => (φ x).re)
  imag : ClassicalField B.d (fun x => (φ x).im)

lemma AtSystem.parts (H : AtSystem β U c h u p I T D a s P₀)
    (hr : P₀.Good r ζ) (he : BasisRep B T s e) (hz : RealizesC B φ₁ (P₀.zC r ζ)) :
    coeffs B.d β.field c h e (fun x => (φ₁ x).re) = 0 ∧
    coeffs B.d β.field c h e (fun x => (φ₁ x).im) = 0 := by
  obtain ⟨h₁,h₂⟩ := system_complex H.selected.gap H.nz H.eq hr
  have ha := h₁.remove H.nz H.selected.gap.ortho
  have hb := h₂.remove H.nz H.selected.gap.ortho
  have hl : P₀.frame = put T s := by rw [H.eq]; rfl
  rw [coeffs_rep H.square H.nz he.rep hz.re,coeffs_rep H.square H.nz he.rep hz.im,
    System.zC,map_sub (field B).re,map_sub (field B).im,System.liftC,RealForm.re_extend,RealForm.im_extend,hl]
  exact ⟨ha,hb⟩

lemma AtSystem.complexEquation (H : AtSystem β U c h u p I T D a s P₀)
    (hr : P₀.Good r ζ) (he : BasisRep B T s (C.frame t))
    (hz : RealizedC B (F.z t ζ) (P₀.zC r ζ)) (hg : F.G t ζ = P₀.GC r ζ) :
    ComplexEquation B.d U β.field c h t C F ζ := by
  have hh := H.parts hr he hz.rep
  have hl : P₀.frame = put T s := by rw [H.eq]; rfl
  have hw := (realize_complex he.rep ζ).add hz.rep
  rw [System.zC,System.liftC,hl,add_sub_cancel] at hw
  have hc := classical_parts he.classical hz.real hz.imag ζ
  refine ⟨hz.real,hz.imag,hh.1,hh.2,?_⟩
  intro y hy
  rw [hg]
  exact H.project hr he hw hc.1 hc.2 _ (subset_closure hy)


end Corner.Cluster
