module
public import Resonant.Away.Directional
public import Resonant.Zoom.Physical
public import Resonant.Zoom.Flat

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}
open Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}


lemma residual_jets (R : Regime ι) (hr : ResidualFlat B.d U)
    (he : ∀ᶠ i in R.l, Realizes B (residual B.d U (R.h i)) (f i)) (n : ℕ) :
    Jets R true n f := by
  refine Jets.of_spatial ((R.down.eventually (Zoom.residual_flat hr).1).mono
    fun _ hi => (hi trivial).1) he ?_ n
  intro j
  let A := fun i => sSup (Set.range fun x : B.d.closed =>
    ‖iteratedFDeriv ℝ j (residual B.d U (R.h i)) x‖)
  obtain ⟨x,hx⟩ := B.ok.interior_nonempty
  have hs : Nonempty (↥B.d.closed) := ⟨⟨x,subset_closure hx⟩⟩
  refine ⟨A,fun t => ?_,?_⟩
  · filter_upwards [R.down.eventually (Zoom.residual_bound hr j t)] with i hi
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hi _ x.2)
  filter_upwards [R.down.eventually (Zoom.residual_bound hr j 0)] with i hi x hx
  exact le_csSup ⟨_,by rintro _ ⟨y,rfl⟩; exact hi _ y.2⟩ ⟨⟨x,hx⟩,rfl⟩

lemma displacement (B : Base N) (hw : Weights B.d U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : X B, Realizes B (U h) u → ‖u-mean B‖ ≤ C := by
  obtain ⟨_,_,C,hC,hb⟩ := hw
  refine ⟨C*(1+‖gap B‖),by positivity,?_⟩
  filter_upwards [hb,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds zero_lt_one)] with h hh hp hl u hu
  change 0 < h at hp
  change h ≤ 1 at hl
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,← hu x,mean_apply]
  have hb := (le_add_of_nonneg_right (abs_nonneg _)).trans (hh _ x.2).2
  rw [Z,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hp,
    div_le_iff₀ hp,weight,mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hb
  have hx : |B.d.q x| ≤ ‖gap B‖ := (Real.norm_eq_abs _).symm.le.trans ((gap B).norm_coe_le_norm x)
  exact (show |U h x-B.d.p x| ≤ 2*|U h x-B.d.p x| by linarith [abs_nonneg (U h x-B.d.p x)]).trans
    (hb.trans (mul_le_mul_of_nonneg_left (add_le_add hl hx) hC.le))

lemma bounded_reference (B : Base N) (hw : Weights B.d U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : X B, Realizes B (U h) u →
      ‖u‖ ≤ C ∧ ‖V (h^3) u‖ ≤ C := by
  obtain ⟨C,hC,he⟩ := displacement B hw
  refine ⟨max (C+‖mean B‖) (1+2*C),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [he,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds zero_lt_one)] with h hh hp hl u hu
  have hh' := hh u hu
  refine ⟨le_trans ?_ (le_max_left ..),le_trans ?_ (le_max_right ..)⟩
  · simpa using (norm_add_le (u-mean B) (mean B)).trans (add_le_add hh' le_rfl)
  unfold V
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (le_of_lt (show 0 < h from hp)) _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (le_of_lt (show 0 < h from hp)) hl)).trans
      (ContinuousMap.norm_le _ zero_le_one |>.mpr fun _ => by simp)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hh' (by norm_num)


lemma reference_eq {u p : X B} (hh : 0 < h) (hs : ClassicalField B.d (U h))
    (hu : Realizes B (U h) u) (hp : Realizes B (residual B.d U h) p) :
    h^3 • u = S B (rhs (h^3) u 0 + h^2 • p) := by
  apply classical_eq (pow_pos hh _) hs hu
  intro x
  simp only [rhs,add_zero,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,← hu x,← hp x,
    gap_apply,mean_apply,residual,F]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hh.ne')]
  ring

lemma Cost.pow (R : Regime ι) (m : ℕ) : Cost R false (fun i => R.h i ^ m) := by
  simpa using Cost.power R (m : ℝ)

lemma Jets.resolve (hf : Jets R b n f)
    (he : ∀ᶠ i in R.l, R.h i ^ 3 • u i = S B (f i)) :
    Jets R b (n+1) u := by
  refine (hf.gain.smul (Cost.power R (-(3:ℕ):ℝ))).congr ?_
  filter_upwards [he,R.pos] with i hi hp
  rw [Real.rpow_neg hp.le,Real.rpow_natCast,← hi,inv_smul_smul₀ (pow_ne_zero _ hp.ne')]

lemma Jets.smooth {φ : Field N} (R : Regime ι) (n : ℕ) (hs : Smooth B.d.closed φ) :
    Jets R false n (fun _ => restricted B hs) :=
  Jets.const R ((curve_const B hs n ⊤).reg (t := 0) trivial)

lemma reference_jets (hs : SmoothN B.d U) (hw : Weights B.d U) (hr : ResidualFlat B.d U)
    (hu : ∀ᶠ i in R.l, Realizes B (U (R.h i)) (u i)) (n : ℕ) :
    Jets R false n u := by
  induction n with
  | zero =>
    obtain ⟨C,hC,hb⟩ := bounded_reference B hw
    exact Cost.of_le (Rate.const R hC.le)
      (((R.down.eventually hb).and hu).mono fun i hi => (hi.1 (u i) hi.2).1)
  | succ n ih =>
    let p := fun i => trace B (residual B.d U (R.h i))
    have hp : ∀ᶠ i in R.l, Realizes B (residual B.d U (R.h i)) (p i) :=
      (R.down.eventually (Zoom.residual_flat hr).1).mono fun _ hi => trace_eq B (hi trivial).1
    have hq : Jets R false n (fun _ => gap B) := Jets.smooth R n B.ok.gap_smooth
    have ha := ih.sub (Jets.smooth (B := B) R n B.ok.mean_smooth)
    have hf : Jets R false n (fun i => rhs (R.h i ^ 3) (u i) 0 + R.h i ^ 2 • p i) := by
      simp only [rhs,add_zero,sq]
      exact (((ih.smul (Cost.pow R 3)).add (hq.mul hq)).sub (ha.mul ha)).add
        ((residual_jets R hr hp n).bounded.smul ((Cost.h R).mul (Cost.h R)))
    refine hf.resolve ?_
    filter_upwards [R.pos,R.down.eventually (Zoom.smoothN hs),hu,hp] with i hi hi' hui hpi
    exact reference_eq hi hi'.1 hui hpi


lemma potential_jets (hu : Jets R false n u) :
    Jets R false n (fun i => V (R.h i ^ 3) (u i)) := by
  have h₁ : Jets R false n (fun _ => (1 : X B)) :=
    Jets.smooth (φ := fun _ => (1:ℝ)) R n (fun _ _ => contDiffAt_const)
  exact (h₁.smul (Cost.pow R 3)).sub
    ((hu.sub (Jets.smooth R n B.ok.mean_smooth)).smul (Cost.const R (2:ℝ)))

lemma Jets.neg (hu : Jets R b n u) : Jets R b n (fun i => -u i) := by
  simpa only [neg_one_smul] using hu.smul (Cost.const R (-1:ℝ))

lemma correction_jets (hu : ∀ n, Jets R false n u) (hf : ∀ n, Jets R true n f)
    (hw : Cost R true w) (he : ∀ᶠ i in R.l,
      R.h i ^ 3 • w i = S B (V (R.h i ^ 3) (u i)*w i + R.h i • (-(f i + w i ^ 2))))
    (n : ℕ) : Jets R true n w := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    refine ((ih.mul (potential_jets (hu n))).add
      (((hf n).add (ih.mul ih.bounded)).neg.smul (Cost.h R))).resolve ?_
    filter_upwards [he] with i hi
    rwa [mul_comm (w i),← sq]

end Corner.Away
