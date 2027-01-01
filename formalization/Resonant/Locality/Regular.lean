module
public import Resonant.Locality.Side

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma mode_floor (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (F h))
    (hm : Mode d h (F h) b u) (hl : ∀ x ∈ d.closed, c ≤ Z d F h x) : c ≤ b := by
  obtain ⟨x,hx,hne,he⟩ := Away.mode_peak hd hm
  have hi := mode_eq hd hh hu hm hx
  have ha : (Z d F h x - b) * u x ^ 2 ≤ 0 := by
    rw [sq,← mul_assoc,← hi,mul_assoc,mul_comm (Lap _ _)]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he
  exact (hl _ hx).trans (sub_nonpos.mp (nonpos_of_mul_nonpos_left ha (sq_pos_of_ne_zero hne)))

namespace Site
variable (P : Site v B D U F S a) (hS : Along R S)
include P hS

lemma read : ∀ᶠ i in R.l, Realizes B (F (R.h i)) (sample B (F (R.h i))) :=
  (P.regular hS).mono fun _ hi => read_sample B (classical_cont hi.1)

lemma jets (n : ℕ) : Jets R false n (fun i => sample B (F (R.h i))) := by
  have hr (k : ℕ) : Jets R false k (fun i => sample B (U (R.h i))) :=
    reference_jets P.ref.1 P.ref.2.2.1 P.ref.2.1
      ((R.down.eventually (Zoom.smoothN P.ref.1)).mono
        fun _ hi => read_sample B (classical_cont hi.1)) k
  rcases P.actual with rfl|⟨hs,_⟩
  · exact hr n
  induction n with
  | zero =>
    simpa only [Away.Jets,sub_add_cancel] using (P.close hS).bounded.add (hr 0).value
  | succ n ih =>
    have hq : Jets R false n (fun _ => gap B) := Jets.smooth R n B.ok.gap_smooth
    have ha := ih.sub (Jets.smooth (B := B) R n B.ok.mean_smooth)
    have hf : Jets R false n (fun i => rhs (R.h i ^ 3) (sample B (F (R.h i))) 0) := by
      simp only [rhs,add_zero,sq]
      exact ((ih.smul (Cost.pow R 3)).add (hq.mul hq)).sub (ha.mul ha)
    refine hf.resolve ?_
    filter_upwards [R.pos,R.down.eventually hs,hS,P.read hS] with i hi hi' ht hui
    have hh := (hi' ht).1
    have hz : Realizes B (residual B.d F (R.h i)) 0 := by
      intro x
      rw [residual,Zoom.solves_closed B.ok hh x.2,zero_div]
      rfl
    simpa using reference_eq hi hh.2.1 hui hz

lemma floor : ∃ C > 0, ∀ᶠ i in R.l, ∀ b, Level B.d (R.h i) (F (R.h i)) b → -C ≤ b := by
  obtain ⟨c,hc,C,hC,h⟩ := P.ref.2.2.1
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [P.zclose hS 0,R.down.eventually h,P.regular hS,R.pos] with i hi he h₁ hp b hb
  obtain ⟨u,hu⟩ := hb
  apply mode_floor B.ok hp h₁.1 hu
  intro x hx
  have hz := hi _ hx
  rw [Pi.sub_apply,Real.rpow_zero] at hz
  have h₀ : 0 ≤ c * weight B.d (R.h i) x := by unfold weight; positivity
  linarith [(abs_le.mp hz).1,(he _ hx).1]

end Site

end Corner.Locality
