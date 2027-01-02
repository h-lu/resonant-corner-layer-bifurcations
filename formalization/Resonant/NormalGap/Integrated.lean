module
public import Resonant.NormalGap.Compare

@[expose] public noncomputable section
namespace Corner.NormalGap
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
def energy (d : Data N) (h : ℝ) (y : E N) (f : Line) :=
  ∫ r in window d, jac d y r * (h^2 * deriv f r ^ 2)

def potentialEnergy (d : Data N) (U : Family N) (h : ℝ) (y : E N) (f : Line) :=
  ∫ r in window d, jac d y r * (Z d U h (d.atR y r) * f r ^ 2)

lemma energy_nonneg (hd : Geometry d) (hy : y ∈ d.surface) (h : ℝ) (f : Line) :
    0 ≤ energy d h y f :=
  win_nonneg fun _ hr => mul_nonneg (jac_pos hd hy hr).le
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma mass_int (hf : Local d f) (y : E N) :
    IntegrableOn (fun t => jac d y t * f t ^ 2) (window d) :=
  win_int ((Tube.jac_cont d y).continuousOn.mul (hf.cont.pow 2))

lemma energy_int (hf : Local d f) (y : E N) (h : ℝ) :
    IntegrableOn (fun t => jac d y t * (h^2 * deriv f t ^ 2)) (window d) :=
  win_int ((Tube.jac_cont d y).continuousOn.mul (continuousOn_const.mul (hf.slope.pow 2)))

lemma potential_int (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hf : Local d f) :
    IntegrableOn (fun t => jac d y t * (Z d U h (d.atR y t) * f t ^ 2)) (window d) :=
  win_int ((Tube.jac_cont d y).continuousOn.mul
    ((radial_cont hu.geom hy hu.potential).mul (hf.cont.pow 2)))

lemma low (hu : Counting.Lower d U c C h) (hy : y ∈ d.surface) (hf : Local d f) :
    -C * mass d y f ≤ potentialEnergy d U h y f := by
  rw [mass,potentialEnergy,← integral_const_mul]
  apply setIntegral_mono_on ((mass_int hf y).const_mul _) (potential_int hu hy hf) measurableSet_Icc
  intro t ht
  have he : -C ≤ Z d U h (d.atR y t) := by
    have hl := hu.low _ (ray_mem hu.geom hy ht)
    have hn := mul_nonneg hu.small.le (zero_le_one.trans (Counting.weight_ge hu.pos d (d.atR y t)))
    linarith
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (jac_pos hu.geom hy ht).le

def modelEnergy (v : Normal) (d : Data N) (D : Set (E N)) (h : ℝ) (y : E N) (f : Line)
    (r : ℝ) := h^2 * deriv f r ^ 2 + 2*W₀ v d D y (r/h)*f r ^ 2

lemma model_int (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ d.surface)
    (hf : ContDiff ℝ 1 f) (h : ℝ) :
    IntegrableOn (modelEnergy v d D h y f) (window d) :=
  win_int (((continuous_const.mul ((hf.continuous_deriv le_rfl).pow 2)).add
    ((continuous_const.mul (W_cont hv hd hl hy h)).mul (hf.continuous.pow 2))).continuousOn)

lemma model_near (hc : Cut k d.r₀) :
    normalForm v d D h y (test d y k f) =
      ∫ t in window d, modelEnergy v d D h y (test d y k f) t := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have he := test_off (y := y) (f := f) hc ht
  simp [modelEnergy,he.eq_of_nhds,he.deriv_eq]



lemma test_mass (hc : Cut k d.r₀) :
    (∫ r, (test d y k f r)^2) = ∫ r in window d, (test d y k f r)^2 := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ ht => by simp [(test_off hc ht).eq_of_nhds])).symm

lemma compare (hv : Calibrated v) (hu : Counting.Lower d U c C h)
    (hl : Label d D) (hy : y ∈ d.surface) (hp : Ready v d D U χ γ ε h k)
    (hε : 0 ≤ ε) (hf : Local d f) :
    normalForm v d D h y (test d y k f) - γ*(∫ r, (test d y k f r)^2) ≤
      (1+ε) * energy d h y f + potentialEnergy d U h y f +
        (2*ε + ε^2 - γ) * mass d y f := by
  have ht := test_reg hu.geom hy hp.cut hf
  have hi := model_int hv hu.geom hl hy ht h
  have hj : IntegrableOn (fun t => test d y k f t ^ 2) (window d) :=
    win_int (ht.continuous.pow 2).continuousOn
  have h₁ := (energy_int hf y h).const_mul (1+ε)
  have h₂ := potential_int hu hy hf
  have h₃ := (mass_int hf y).const_mul (2*ε+ε^2-γ)
  rw [model_near hp.cut,test_mass hp.cut,← integral_const_mul,← integral_sub hi (hj.const_mul _),
    energy,potentialEnergy,mass,← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  erw [← integral_add (h₁.add h₂) h₃]
  apply setIntegral_mono_on (hi.sub (hj.const_mul γ)) ((h₁.add h₂).add h₃) measurableSet_Icc
  intro t ht
  simp only [Pi.add_apply,Pi.sub_apply,modelEnergy]
  linarith only [kinetic hu.geom hy hp hε hu.pos hf ht,potential hu.geom hy hp hε ht f]


end Corner.NormalGap
