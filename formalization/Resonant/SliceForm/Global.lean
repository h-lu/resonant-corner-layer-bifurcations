module
public import Resonant.Velocity.Reduction
public import Resonant.SliceForm.Exterior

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

def balance (d : Data N) (U : Family N) (h l K δ : ℝ) (ψ u : Field N) (x : E N) :=
  Virial.weak d U h l ψ u x + K*h^2 * Virial.moment d h ψ x - δ * u x ^ 2

lemma balance_cont (hs : Counting.Lower d U c C h) (hψ : ClassicalField d ψ)
    (hu : ClassicalField d u) (l K δ : ℝ) : ContinuousOn (balance d U h l K δ ψ u) d.closed :=
  ((weak_cont hs hψ hu l).add (continuousOn_const.mul (Virial.moment_cont hs.geom h hψ))).sub
    (continuousOn_const.mul ((Counting.cont hu).pow 2))

lemma inside_balance (hs : Counting.Lower d U c C h) (hy : y ∈ d.surface)
    (hψ : ClassicalField d ψ) (hu : ClassicalField d u)
    (he : δ * mass d y (trace d y u) - K*h^2 * slice d y (Virial.moment d h ψ) ≤
      slice d y (Virial.weak d U h l ψ u)) :
    0 ≤ slice d y (balance d U h l K (min 1 δ) ψ u) := by
  have hd := hs.geom
  have hf := win_int (weighted_cont hd hy (weak_cont hs hψ hu l))
  have hg := win_int (weighted_cont hd hy (Virial.moment_cont hd h hψ))
  have hh : IntegrableOn (fun r => jac d y r * trace d y u r ^ 2) (window d) :=
    win_int ((Tube.jac_cont d y).continuousOn.mul ((trace_local hd hy hu).cont.pow 2))
  have hi : IntegrableOn (fun r => weighted d y (Virial.weak d U h l ψ u) r +
      K*h^2 * weighted d y (Virial.moment d h ψ) r) (window d) :=
    hf.add (hg.const_mul _)
  have hm := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) δ) (mass_nonneg hd hy (trace d y u))
  have ht : 0 ≤ slice d y (Virial.weak d U h l ψ u) + K*h^2 * slice d y (Virial.moment d h ψ) -
      min 1 δ * mass d y (trace d y u) := by linarith
  refine ht.trans_eq ?_
  rw [slice,slice,mass,← integral_const_mul,← integral_const_mul,← integral_add hf (hg.const_mul _),
    ← integral_sub hi (hh.const_mul _),slice]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  simp only [weighted,balance,trace]
  ring

lemma global (hs : Counting.Lower d U c C h) (hb : Virial.Bounds T B)
    (ht : h * (B*(C+2)) ≤ c) (hv : Calibrated v) (hl : Label d D) (hχ : Cut χ d.r₀)
    (he : Fibre T D v χ U δ K h) (hk : 0 < K)
    (hl' : l ≤ min 1 δ) (hm : Mode d h (U h) l ψ) :
    let u := rest T D v χ h ψ
    min 1 δ * Pairing d u u ≤ K*h^2 * ∫ x in d.Ω, Virial.moment d h ψ x := by
  intro u
  have hd := hs.geom
  have hu : ClassicalField d u := rest_reg hv hd T hl hχ hs.pos hm.1
  have hi := combine hd T (balance_cont hs hm.1 hu l K (min 1 δ)) (fun y hy =>
    inside_balance hs hy hm.1 hu (he y hy ψ hm.1 l (hl'.trans (min_le_right ..)))) (by
      intro x hx ho
      apply sub_nonneg.mpr
      exact (exterior hs hb ht hl (hl'.trans (min_le_left ..)) (min_le_left ..) hx ho).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (moment_pos ..))))
  obtain ⟨hw,h0⟩ := Virial.weak_test hs hm (f := u) (fun _ hx => (hu.1 _ hx).of_le (by decide))
  have hg := Counting.int hd (Virial.moment_cont hd h hm.1)
  have hj : IntegrableOn (fun x => u x ^ 2) d.Ω :=
    Counting.int hd ((Counting.cont hu).pow 2)
  have ha : IntegrableOn (fun x => Virial.weak d U h l ψ u x + K*h^2 * Virial.moment d h ψ x)
      d.Ω := hw.add (hg.const_mul _)
  unfold balance at hi
  rw [integral_sub ha (hj.const_mul _),integral_add hw (hg.const_mul _),h0,zero_add,
    integral_const_mul,integral_const_mul] at hi
  simpa only [Pairing,sq] using sub_nonneg.mp hi



theorem remainder (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hu : Reference v d D U) : RemainderBound T v D U := by
  have hp := hd.tube.1
  obtain ⟨χ,hg⟩ := RefBuild.gate_exists (show 0 < d.r₀/4 by positivity)
    (show d.r₀/4 < d.r₀/2 by linarith)
  have hχ := cutoff (d := d) (by positivity) hg (by linarith)
  obtain ⟨δ,hδ,K,hK,hf⟩ := fibre hv hd T hl hu hχ
  obtain ⟨B,hb⟩ := Virial.bounds hd T
  obtain ⟨c,hc,C,hC,hs⟩ := Counting.lower hd hu.1 hu.2.2.1
  obtain ⟨M,hM,hm⟩ := Virial.moment_bound (U := U) hd hc hC
  have ht : Tendsto (fun h => h * (B*(C+2))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (B*(C+2))
  have hmin := lt_min (show (0:ℝ) < 1 by norm_num) hδ
  refine ⟨χ,_,hχ,min 1 δ,hmin,K*M/(min 1 δ),by positivity,?_⟩
  filter_upwards [hs,hf,ht.eventually (gt_mem_nhds hc)] with h hs hf ht l he ψ hψ
  have h₁ := (le_abs_self _).trans he
  have h₂ := global hs hb (le_of_lt ht) hv hl hχ.cut hf hK h₁ hψ
  have h₃ := hm _ hs _ (h₁.trans (min_le_left ..)) _ hψ
  intro u
  apply le_of_mul_le_mul_left _ hmin
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_)
  field_simp


end Corner.SliceForm
