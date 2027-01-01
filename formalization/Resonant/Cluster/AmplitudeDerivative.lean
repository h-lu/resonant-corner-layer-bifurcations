module
public import Resonant.Cluster.FlatValue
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

def dz (P : System B k) (r : ℝ) (v : ComplexAmp k) :=
  fderiv ℝ (fun ζ => (field B).re (P.zC r ζ)) 0 v

def dr (P : System B k) (r : ℝ) (v : ComplexAmp k) (L : XC B →L[ℝ] X B) :=
  fderiv ℝ (fun ζ => L (P.wave r ζ)) 0 v

lemma dz_eq {P : System B k} (h : ∀ᶠ ζ in 𝓝 0, P.Good r ζ) (v : ComplexAmp k) :
    dz P r v = -P.inv (twice ((field B).re (P.wave r 0)) (dr P r v (field B).re) -
      twice ((field B).im (P.wave r 0)) (dr P r v (field B).im)) := by
  have hw := (h.self_of_nhds.waveC.restrict_scalars ℝ).differentiableAt (by simp)
  have hd (L : XC B →L[ℝ] X B) :=
    (L.differentiableAt.comp _ hw).hasFDerivAt
  have hs := ((d_square (hd (field B).re)).sub (d_square (hd (field B).im))).const_add P.error
  have hh := (P.inv.hasFDerivAt.comp 0 hs).neg
  exact DFunLike.congr_fun (hh.congr_of_eventuallyEq
    (f₁ := fun ζ => (field B).re (P.zC r ζ)) (h.mono fun _ h => h.real_correction)).fderiv v

lemma partial_field {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : ι → ℝ × Z → X B} {v : ι → Z}
    (hu : Fields R (fun i => (τ i,0)) false (n+1) j u) (hv : Cost R false v) :
    Fields R τ false n j (fun i t => fderiv ℝ (fun a => u i (t,a)) 0 (v i)) := by
  have hh := hu.next ((Cost.zero (Y := ℝ) R false).prod hv)
  apply (hh.pre (σ := τ) (ContinuousLinearMap.inl ℝ ℝ Z)).congr
  filter_upwards [hu.reg] with i hi
  have hc : ContinuousAt (fun t => (t,(0:Z))) (τ i) := by fun_prop
  filter_upwards [hc.eventually (nearby hi)] with t ht
  exact DFunLike.congr_fun (ht.hasFDerivAt.comp 0
    ((hasFDerivAt_const t (0:Z)).prodMk (hasFDerivAt_id (0:Z)))).fderiv (v i)

lemma twice_fields (hf : Fields R θ true n j f₀) (hg : Fields R θ false n j g₀) :
    Fields R θ true n j (fun i y => twice (f₀ i y) (g₀ i y)) := by
  simp only [twice_apply]
  exact (hf.timesField hg).smul (Run.const R θ n (2:ℝ))


end Corner.Cluster
