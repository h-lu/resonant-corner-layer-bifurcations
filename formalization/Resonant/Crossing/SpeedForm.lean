module
public import Resonant.Crossing.Velocity
public import Resonant.Reference.LogOne
public import Corner.Comparison

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}

lemma P_scaled (d : Data N) (U : Family N) (φ : Field N) (x : E N) (hh : 0 < h) :
    P d h (U h) φ x = h^2 * (-(Lap φ x) + scalarPot d U h x * φ x) := by
  rw [scalarPot,Z,P,Lin]
  field_simp

lemma log_P (hh : At B U h) (hm : Mode B.d h (U h) a φ)
    (hx : x ∈ B.d.Ω) :
    logD 1 (fun t => P B.d t (U t) φ x) h =
      2*a*φ x + h^3 * (changeH (scalarPot B.d U) h x * φ x) := by
  have hp := hh.pos
  have ha := changeH_deriv ((hh.scalar_reg (subset_closure hx)).differentiableAt one_ne_zero)
  have hb := ((hasDerivAt_id' h).pow 2).mul ((ha.mul_const (φ x)).const_add (-(Lap φ x)))
  have hc := hb.congr_of_eventuallyEq
    ((lt_mem_nhds hp : ∀ᶠ t in 𝓝 h, 0 < t).mono fun t ht => P_scaled B.d U φ x ht)
  have he := (P_scaled B.d U φ x hp).symm.trans (hm.2.2 _ hx)
  rw [RefBuild.log_one hc.differentiableAt,hc.deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  linear_combination 2 * he

lemma speed_pair (hh : At B U h) (hm : Mode B.d h (U h) a φ)
    (hv : ∀ x : B.d.closed, φ x = v x)
    (hp : ∀ x : B.d.closed, changeH (scalarPot B.d U) h x = p x) :
    speedForm B.d U h φ = 2*a + h^3 * pair B v (p*v) := by
  have hn := (pair_rep (B := B) hv hv).trans hm.2.1
  let w := (2*a) • v + h^3 • (p*v)
  have he : speedForm B.d U h φ = pair B v w := by
    rw [pair_field,speedForm,Pairing,Pairing]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
    have hk := subset_closure hx
    rw [log_P hh hm hx,extn_eq v hk,extn_eq w hk]
    simp only [w,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.mul_apply,← hv,← hp]
  rw [he]
  simp only [w,map_add,map_smul,smul_eq_mul,hn,mul_one]

lemma Interval.speed (hs : Interval B U ε) (hh : h ∈ Ioo 0 ε)
    (hi : DifferentiableAt ℝ (reduced B U i) h) :
    DifferentiableAt ℝ (level B U i) h ∧
      ∃ φ, Mode B.d h (U h) (level B U i h) φ ∧
        h * deriv (level B U i) h = speedForm B.d U h φ := by
  obtain ⟨p,hp,he⟩ := hs.derivative hh
  obtain ⟨v,hv,hn,hb⟩ := slope_identity hp.hasDerivAt hi.hasDerivAt
    ((isOpen_Ioo.eventually_mem hh).mono fun _ ht => (hs _ ht).fixed i)
  obtain ⟨φ,hφ,ht⟩ := (hs _ hh).realize hv hn
  have hd := ((hasDerivAt_id' h).pow 2).mul hi.hasDerivAt
  have hd' := hd.congr_of_eventuallyEq (Eventually.of_forall (level_eq B U i))
  refine ⟨hd'.differentiableAt,φ,hφ,?_⟩
  rw [hd'.deriv,speed_pair (hs _ hh) hφ ht he,level_eq B U i h,hb]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  ring

lemma Interval.speeds (hs : Interval B U ε) (i : ℕ) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), DifferentiableAt ℝ (level B U i) h ∧
      ∃ φ, Mode B.d h (U h) (level B U i h) φ ∧
        h * deriv (level B U i) h = speedForm B.d U h φ := by
  filter_upwards [hs.ae_derivative i,ae_restrict_mem measurableSet_Ioo] with h hi hh
  exact hs.speed hh hi

end Corner.Crossing
