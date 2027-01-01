module
public import Resonant.SliceForm.Weight

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

lemma weak_cont (hs : Counting.Lower d U c C h) (hψ : ClassicalField d ψ)
    (hu : ClassicalField d u) (l : ℝ) :
    ContinuousOn (Virial.weak d U h l ψ u) d.closed :=
  (continuousOn_const.mul ((Counting.grad hu).inner (𝕜 := ℝ) (Counting.grad hψ))).add
    (((hs.potential.sub continuousOn_const).mul (Counting.cont hu)).mul (Counting.cont hψ))

lemma orthogonal (hd : Geometry d) (hy : y ∈ d.surface) (x z : E N) :
    ⟪z,x⟫ = ⟪x,d.normal y⟫ * ⟪z,d.normal y⟫ +
      ⟪Corner.project d y x,Corner.project d y z⟫ := by
  rw [real_inner_comm x z,Corner.project,inner_sub_left,real_inner_smul_left,perp hd hy,
    mul_zero,sub_zero,Corner.project,inner_sub_right,real_inner_smul_right,
    real_inner_comm z (d.normal y)]
  ring

lemma decompose (hd : Geometry d) (hy : y ∈ d.surface) (hψ : ClassicalField d ψ)
    (hu : ClassicalField d u) (hr : r ∈ window d) :
    weighted d y (Virial.weak d U h l ψ u) r =
      form d U h l y (trace d y ψ) (trace d y u) r +
        jac d y r * h^2 * ⟪physical d y ψ r,physical d y u r⟫ := by
  rw [weighted,Virial.weak,orthogonal hd hy,form,trace_deriv hd hy hψ hr,
    trace_deriv hd hy hu hr]
  unfold physical trace
  ring

def cost (B C : ℝ) := (B*(1+B))^2 * C^2

lemma absorption (hd : Geometry d) (hb : MetricBound T B) (hc : Virial.Bounds T C)
    (hy : y ∈ d.surface) (hψ : ClassicalField d ψ) (hu : ClassicalField d u)
    (hr : r ∈ window d) (hh : 0 < h) :
    ⟪flat d y ψ r,flat d y u r⟫ - ⟪physical d y ψ r,physical d y u r⟫ ≤
      ‖flat d y u r‖^2 / 2 + cost B C * Virial.moment d h ψ (d.atR y r) := by
  let t := B*(1+B) * |r| * ‖gradient ψ (d.atR y r)‖
  have ht : t^2 ≤ cost B C * Virial.moment d h ψ (d.atR y r) := by
    unfold t cost
    rw [mul_pow,mul_pow,sq_abs,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (moment_near hd hc hy hr hh) (sq_nonneg _)
  refine (metric_error hd hb hy hψ hu hr).trans ?_
  change t * _ ≤ _
  linarith only [ht,sq_nonneg (t-‖flat d y u r‖),sq_nonneg t]

lemma pointwise (hd : Geometry d) (hb : MetricBound T B) (hc : Virial.Bounds T C)
    (hy : y ∈ d.surface) (hψ : ClassicalField d ψ) (hu : ClassicalField d u)
    (hr : r ∈ window d) (hh : 0 < h) (l : ℝ) :
    form d U h l y (trace d y ψ) (trace d y u) r + ⟪field d h y ψ r,field d h y u r⟫ ≤
      weighted d y (Virial.weak d U h l ψ u) r + (1/2) * ‖field d h y u r‖^2 +
        cost B C * h^2 * weighted d y (Virial.moment d h ψ) r := by
  have he := mul_le_mul_of_nonneg_left (absorption hd hb hc hy hψ hu hr hh)
    (mul_nonneg (jac_pos hd hy hr).le (sq_nonneg h))
  rw [decompose hd hy hψ hu hr,field_square hd hy hr,field,field,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc (h * _),← sq,mul_pow,half_sq hd hy hr,weighted]
  linarith only [he]



lemma integrated (hs : Counting.Lower d U c c₀ h) (hb : MetricBound T B) (hc : Virial.Bounds T C)
    (hy : y ∈ d.surface) (hψ : ClassicalField d ψ) (hu : ClassicalField d u) (l : ℝ) :
    (∫ r in window d, form d U h l y (trace d y ψ) (trace d y u) r) +
        dot d (field d h y ψ) (field d h y u) ≤
      slice d y (Virial.weak d U h l ψ u) + 1/2 * size d (field d h y u) +
        cost B C * h^2 * slice d y (Virial.moment d h ψ) := by
  have hd := hs.geom
  have hi := form_int hs hy (trace_local hd hy hψ) (trace_local hd hy hu) l
  have hj := win_int ((field_cont (h := h) hd hy hψ).inner (𝕜 := ℝ) (field_cont (h := h) hd hy hu))
  have hk := win_int (weighted_cont hd hy (weak_cont hs hψ hu l))
  have hm : IntegrableOn (fun r => ‖field d h y u r‖^2) (window d) :=
    win_int ((field_cont hd hy hu).norm.pow 2)
  have hn := win_int (weighted_cont hd hy (Virial.moment_cont hd h hψ))
  have hf : IntegrableOn (fun r => weighted d y (Virial.weak d U h l ψ u) r +
      (1/2) * ‖field d h y u r‖^2) (window d) := hk.add (hm.const_mul _)
  rw [dot,slice,slice,size,← integral_add hi hj,← integral_const_mul,← integral_const_mul,
    ← integral_add hk (hm.const_mul _),← integral_add hf (hn.const_mul _)]
  exact setIntegral_mono_on (hi.add hj) (hf.add (hn.const_mul _)) measurableSet_Icc
    (fun _ hr => pointwise hd hb hc hy hψ hu hr hs.pos l)


end Corner.SliceForm
