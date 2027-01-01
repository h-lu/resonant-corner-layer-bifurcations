module
public import Resonant.PulseTrace.Radius

@[expose] public noncomputable section
namespace Corner.PulseTrace
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace

lemma grade_sum {J : Type} {I : Finset J} {F : J → Batch ι N}
    (hf : ∀ i ∈ I, Grade K ρ n a (F i)) : Grade K ρ n a (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_fast _ _ _ _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma advect_ready (hd : Geometry d) (T : Collar d) (hf : Ready d.closed f) :
    Ready d.surface (advect d f) := by
  filter_upwards [hf] with h hf e t y hy
  have hx := (at_band hd T hy (radius_le e.2)).1
  exact (hf e.1 t _ hx).comp (f := fun z : Point N => (z.1,d.atR z.2 e.2.val)) ((t,h),y)
    (contDiffAt_fst.prodMk ((atR_smooth hd hy _).comp (f := fun z : Point N =>
      (z.2,e.2.val)) ((t,h),y) (contDiffAt_snd.prodMk contDiffAt_const)))

lemma advect_dir (hd : Geometry d) (T : Collar d) (hf : Ready d.closed f) (i : Fin N) :
    LocalEq d.surface (act (some (some i)) (advect d f))
      (∑ j, sheet d (jac d i j) * advect d (act (some (some j)) f)) := by
  filter_upwards [hf] with h hh e t y hy
  let R := fun z => d.atR z e.2.val
  have hr : ContDiffAt ℝ ∞ R y := (atR_smooth hd hy _).comp
    (f := fun z => (z,e.2.val)) y (contDiffAt_id.prodMk contDiffAt_const)
  have hx := (at_band hd T hy (radius_le e.2)).1
  have hc : ContinuousAt (fun z : Point N => (z.1,R z.2)) ((t,h),y) :=
    continuousAt_fst.prodMk (hr.continuousAt.comp (f := Prod.snd) (x := ((t,h),y)) continuousAt_snd)
  filter_upwards [hc.eventually (nearby (hh e.1 t _ hx)),
    continuousAt_snd.eventually ((hr.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with ⟨⟨s,r⟩,x⟩ hf hg
  change fderiv ℝ (f e.1 s r ∘ R) x (RefBuild.axis i) = _
  rw [fderiv_comp _ (d_x (sliced hf)) (hg.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; rw [← NormalODE.decompose (fderiv ℝ R x (RefBuild.axis i))]
  simp only [view,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
  rfl

lemma advect_bound (hd : Geometry d) (T : Collar d) (hf : Uniform d.closed a f) :
    Uniform d.surface a (advect d f) := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨advect_ready hd T hf.ready,fun m => ?_⟩
    obtain ⟨C,hC,hb⟩ := hf.decay m
    exact ⟨C,hC,hb.mono fun _ he e y hy => he e.1 _ (at_band hd T hy (radius_le e.2)).1⟩
  | succ n ih =>
    refine ⟨ih hf,fun α => ?_⟩
    rcases α with _|(_|i)
    · exact ih (hf.act none)
    · exact ih (hf.act (some none))
    apply Grade.congr _ (advect_dir hd T hf.ready i).symm
    apply grade_sum
    intro j _
    have he := (jac_bound hd i j n).mul (ih (hf.act (some (some j))))
    rw [zero_add] at he
    exact he


end Corner.PulseTrace
