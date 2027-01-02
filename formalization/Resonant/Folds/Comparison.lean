module
public import Resonant.Folds.Simple
public import Resonant.Physical.Result

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {k : ℝ} {s : Setup B.d (fun _ => f) h 1 1} {t : Setup B.d (fun _ => g) k 1 1}


def pot (a : ℝ) (u : X B) := ((2:ℝ)/a) • (u-mean B)

lemma pot_cont (ha : a ≠ 0) (u : X B) :
    ContinuousAt (fun p : ℝ × X B => pot p.1 p.2) (a,u) :=
  (continuousAt_const.div continuousAt_fst ha).smul (continuousAt_snd.sub continuousAt_const)

lemma pot_eval (hh : 0 < h) (hu : ∀ x : B.d.closed, f x = u x) (x : B.d.closed) :
    Z B.d (fun _ => f) h x / h^2 = pot (h^3) u x := by
  simp only [Z,pot,ContinuousMap.smul_apply,ContinuousMap.sub_apply,mean_apply,smul_eq_mul,hu]
  field_simp

lemma plain_setup (B : Base N) (hh : 0 < h) (hf : ClassicalField B.d f) :
    Setup B.d (fun _ => f) h 1 1 :=
  ⟨B.ok,hh,hf.1,fun _ _ => contDiffAt_const,fun _ _ => one_pos,one_pos⟩

lemma plain_mass (s : Setup B.d (fun _ => f) h 1 1) (x : Space B.ok) :
    ‖s.K x‖^2 = Pairing B.d (jet x).val (jet x).val := by
  rw [← real_inner_self_eq_norm_sq,s.K_mass (rep x) (rep x)]
  simp [weighted,Pairing]

lemma plain_Q (s : Setup B.d (fun _ => f) h 1 1) (x : Space B.ok) :
    s.Q x x / h^2 = ⟪G B.ok x,G B.ok x⟫ +
      ∫ y in B.d.Ω, Z B.d (fun _ => f) h y / h^2 * (jet x).val y * (jet x).val y := by
  have hh := s.pos
  rw [s.Q_apply,s.pot_ae (rep x) (rep x),add_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne'),
    ← integral_div]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma plain_int (s : Setup B.d (fun _ => f) h 1 1) (x : Space B.ok) :
    Integrable (fun y => Z B.d (fun _ => f) h y / h^2 * (jet x).val y * (jet x).val y)
      (volume.restrict B.d.Ω) := by
  have hi := (rep x).sobolev.1
  exact ((s.int_pot hi hi).div_const (h^2)).congr (Eventually.of_forall fun _ => by dsimp; ring)

lemma Q_comparison (s : Setup B.d (fun _ => f) h 1 1)
    (t : Setup B.d (fun _ => g) k 1 1)
    (hu : ∀ x : B.d.closed, f x = u x) (hw : ∀ x : B.d.closed, g x = w x)
    (x : Space B.ok) :
    s.Q x x / h^2 ≤ t.Q x x / k^2 + dist (pot (h^3) u) (pot (k^3) w) * ‖t.K x‖^2 := by
  rw [plain_Q s x,plain_Q t x,add_assoc,add_le_add_iff_left,plain_mass t x,Pairing,← integral_const_mul]
  have hi := (rep x).sobolev.1
  have hii : Integrable (fun y => (jet x).val y * (jet x).val y)
      (volume.restrict B.d.Ω) := hi.integrable_mul hi
  rw [← integral_add (plain_int t x) (hii.const_mul _)]
  refine integral_mono_ae (plain_int s x)
    ((plain_int t x).add (hii.const_mul _)) ?_
  filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with y hy
  let r : B.d.closed := ⟨y,subset_closure hy⟩
  have h := (pot (h^3) u - pot (k^3) w).norm_coe_le_norm r
  rw [← dist_eq_norm,ContinuousMap.sub_apply,Real.norm_eq_abs] at h
  have hb := (le_abs_self _).trans h
  rw [← pot_eval s.pos hu,← pot_eval t.pos hw] at hb
  have hd := mul_le_mul_of_nonneg_right hb (sq_nonneg ((jet x).val y))
  dsimp only [r] at hd
  linarith only [hd]


end Corner.Folds

