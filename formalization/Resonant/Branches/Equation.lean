module
public import Resonant.Branches.Sheet
public import Resonant.Branches.Vertical

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

open LogBounds
variable {u v₀ : X B} {φ : Field N}

lemma inhomogeneous (hh : 0 < h) (hs : ClassicalField B.d φ)
    (hu : Realizes B φ u) (hv : Realizes B (Corner.F B.d h φ) v₀) :
    eqn (h^3) u 0 = S B v₀ := by
  rw [eqn,sub_eq_iff_eq_add,← map_add]
  apply classical_eq (pow_pos hh _) hs hu
  intro z
  rw [ContinuousMap.add_apply,rhs_apply,ContinuousMap.zero_apply,add_zero,← hu z,← hv z,Corner.F]
  ring

def stateAt (B : Base N) (U : Family N) (h : ℝ) (W : ℝ × ℝ → Field N) (t x : ℝ) :=
  Away.trace B (physicalGraph U h W (t,x))

def mark (B : Base N) (F : Family N) (h t : ℝ) :=
  ((timeH h t)^2 / moment (ref B F t)) • S B (ref B F t)

lemma mark_smooth (hs : ∀ᶠ y in 𝓝 t, joint B F y) (hm : 0 < moment (ref B F t)) :
    ContDiffAt ℝ ∞ (mark B F h) t := by
  have hf := (repr hs).smooth
  have hr : ContDiffAt ℝ ∞ (fun s => moment (ref B F s)) t :=
    ((moment_smooth B).contDiffAt.of_le le_top).comp t hf
  exact (((time_smooth h).contDiffAt.pow 2).div hr hm.ne').smul
    (RankOne.post (B := B) (W := X B) (S B) hf)

lemma vec_eq (hp : GraphPoint B U j h a F W t x) :
    ref B F t = vector B U j (timeH h t) := by
  have hf : joint B F t := hp.joint
  exact ContinuousMap.ext fun z => (hf.rep z).symm.trans (hp.vec z)

lemma state_real (hp : GraphPoint B U j h a F W t x) :
    Realizes B (physicalGraph U h W (t,x)) (stateAt B U h W t x) :=
  Away.trace_eq _ fun z hz => (graph_joint hp hz).comp (f := fun y => ((t,x),y)) z
    (contDiffAt_const.prodMk contDiffAt_id)

lemma observed_state (hp : GraphPoint B U j h a F W t x) :
    pair B (ref B F t) (stateAt B U h W t x) = offsetAt B F U h t + timeH h t * x :=
  (pair_rep (joint.rep (B := B) (F := F) (t := t) hp.joint) (state_real hp)).trans (offset_eq hp)

lemma graph_eq (hp : GraphPoint B U j h a F W t x) :
    eqn ((timeH h t)^3) (stateAt B U h W t x) 0 =
      ((timeH h t)^2 * graphG B U j h a t x) • S B (ref B F t) := by
  have hv : Realizes B (F t) (ref B F t) := joint.rep hp.joint
  have he := (hp.sec.project hp.good hp.vec hp.rep hp.classical).2
  rw [← map_smul]
  apply inhomogeneous hp.sec.reg.pos (lift_classical hp.sec.reg.field hp.classical) (state_real hp)
  intro z
  have hz := he z z.2
  change P B.d _ _ _ z + _ + _ = _ at hz
  rw [lift_identity hp.sec.reg.pos hp.sec.reg.field hp.classical z.2,
    ContinuousMap.smul_apply,smul_eq_mul,← hv z,mul_assoc]
  rw [← add_assoc,hz]

  rfl

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma mass_pos (ht : |t| ≤ h^q) : 0 < moment (ref B F t) := by
  rw [vec_eq (s.zero_graph ht)]
  exact (s.data.rect.spectrum.band.frame t ht).oriented.2

lemma mark_reg (ht : |t| < h^q) : ContDiffAt ℝ ∞ (mark B F h) t :=
  mark_smooth ((continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono
    fun _ hu => (s.zero_graph hu).joint) (s.mass_pos ht.le)

lemma equation (ht : |t| ≤ h^q) (hx : |x| ≤ h^T) :
    let χ := localChart B U j h K F W
    eqn ((timeH h t)^3) (stateAt B U h W t x) 0 = (χ.m t + (χ.Y t x)^2) • mark B F h t := by
  have hs := s.data.tests t ht
  have he : moment (ref B F t) * graphG B U j h ((h^K)^4) t x =
      (localChart B U j h K F W).m t + ((localChart B U j h K F W).Y t x)^2 := by
    rw [vec_eq (s.zero_graph ht)]
    exact Germ.Morse.Strip.square hs hx
  dsimp only
  rw [graph_eq (s.data.graph ht hx),mark,← he,smul_smul]
  congr 1
  field_simp [(s.mass_pos ht).ne']

end Local

end Corner.Turning
