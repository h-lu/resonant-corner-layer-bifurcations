module
public import Resonant.PulsePrep.Residual
public import Resonant.RankOne.Differential

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}

lemma log_tail (hh : 0 < h) (ha : ContDiffAt ℝ ∞ (Function.uncurry (A₀ i u₀)) (h,x))
    (ht : ContDiff ℝ ∞ (tail p u₀ i)) (l : ℕ) :
    logD l (fun t => residual (p.dataAt d u₀) (adjusted p d A₀ i u₀) t x) h =
    logD l (fun t => residual (p.earlier d u₀ i) (A₀ i u₀) t x) h -
      h*Lap (tail p u₀ i) x := by
  have hz : ContDiffAt ℝ ∞ (fun t => residual (p.earlier d u₀ i) (A₀ i u₀) t x) h := by
    have hs := contDiffAt_id.prodMk (contDiffAt_const (c := x) (𝕜 := ℝ) (n := ∞) (x := h))
    have hu := ha.comp (f := fun t => (t,x)) h hs
    have hv := (RankOne.lap_joint ha).comp (f := fun t => (t,x)) h hs
    exact ((((contDiffAt_id.pow 3).neg.mul hv).add ((hu.sub contDiffAt_const).pow 2)).sub
      (contDiffAt_const.pow 2)).div (contDiffAt_id.pow 2) (pow_ne_zero _ hh.ne')
  have he : (fun t => residual (p.dataAt d u₀) (adjusted p d A₀ i u₀) t x) =ᶠ[𝓝 h]
      fun t => residual (p.earlier d u₀ i) (A₀ i u₀) t x - t*Lap (tail p u₀ i) x := by
    have hm := (ha.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [lt_mem_nhds hh,
      (show ContinuousAt (fun t => (t,x)) h by fun_prop).eventually hm] with t ht' hr
    have hc : ContDiffAt ℝ 2 (A₀ i u₀ t) x :=
      hr.comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
    have hl : Lap (A₀ i u₀ t + tail p u₀ i) x = Lap (A₀ i u₀ t) x + Lap (tail p u₀ i) x :=
      hc.laplacian_add (ht.contDiffAt.of_le (by simp))
    have hp : tail p u₀ i x = (p.dataAt d u₀).p x - (p.earlier d u₀ i).p x :=
      congrFun (diff_mean p d u₀ i).symm x
    rw [adjusted_eq]
    simp only [residual,F,hl,Pi.add_apply,hp,
      show (p.dataAt d u₀).q = (p.earlier d u₀ i).q from rfl]
    have ht0 : 0 < t := ht'
    field_simp
    ring
  have hc : ContDiffAt ℝ ∞ (fun t => t*Lap (tail p u₀ i) x) h :=
    contDiffAt_id.mul contDiffAt_const
  rw [RefBuild.log_congr he l,RefBuild.log_sub hz hc,log_linear]



lemma Stage.smooth (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W) (i : ℕ) :
    Smooth d.closed (p.e i) ∧ Smooth d.closed (p.f i) := by
  obtain ⟨_,_,_,_,hs⟩ := q.built.2.1.1
  exact ⟨(hs i).2.2.2.1,(hs i).2.2.2.2.1⟩

theorem Stage.split (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hh : h ∈ Icc (p.H i/2) (2*p.H i)) (hu : Box u₀) (hw : Box w₀)
    (t : ℝ) (hx : x ∈ d.closed) (l : ℕ) :
    let r := move u₀ w₀ t
    logD l (fun s => residual (p.dataAt d r) (adjusted p d A₀ i r) s x) h =
      err p d A₀ i l h r x + (h / p.H i) *
        (p.S i * (r i).1 * fast (p.H i) (p.e i) x +
         p.nu i * (r i).2 * fast (p.H i) (p.f i) x) := by
  let r := move u₀ w₀ t
  have ht (j) : ContDiff ℝ ∞ (tail p r j) := by
    unfold r
    rw [q.terms.tail_move hu hw]
    exact (q.terms.tail_reg hu j).add (contDiff_const.smul (q.terms.tail_reg hw j))
  have hp := q.built.1.1 i
  have hz := log_tail (p := p) (d := d) (A₀ := A₀) ((half_pos hp).trans_le hh.1)
    ((((q.past i).small h hh).1 r).2 x hx) (ht i) l
  have he : Lap (tail p r i) x = Lap (tail p r (i+1)) x + Lap (p.term r i) x := by
    rw [tail_step p r i]
    exact ((ht _).contDiffAt.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add
      ((q.terms.reg r i).contDiffAt.of_le (by simp))
  obtain ⟨h₁,h₂⟩ := q.smooth i
  dsimp only
  rw [hz,he,lap_term (h₁ _ hx) (h₂ _ hx)]
  simp only [err,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,fast,r]
  field_simp
  ring

lemma middle (hh : Down p.H) (i : ℕ) : p.H i ∈ Icc (p.H i/2) (2*p.H i) :=
  ⟨half_le_self (hh.1 i).le,by linarith [hh.1 i]⟩

theorem Stage.center_split (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hu : Box u₀) (hw : Box w₀) (i : ℕ) (t : ℝ) :
    let r := move u₀ w₀ t
    EqOn (residual (p.dataAt d r) (adjusted p d A₀ i r) (p.H i))
      (fun x => err p d A₀ i 0 (p.H i) r x +
        (p.S i * (r i).1 * fast (p.H i) (p.e i) x +
         p.nu i * (r i).2 * fast (p.H i) (p.f i) x)) d.closed := by
  intro r x hx
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,div_self (q.built.1.1 i).ne',one_mul]
    using q.split (middle q.built.1 i) hu hw t hx 0


end Corner.PulsePrep
