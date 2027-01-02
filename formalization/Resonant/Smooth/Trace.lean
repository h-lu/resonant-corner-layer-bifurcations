module
public import Resonant.Smooth.Matrix

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}


lemma Gain.entries (ih : Gain d n) (hd : Geometry d) (hg : ClassicalField d g)
    (hb : Bar d (n+2) g) (hL : Bar d (n+1) (Lap g)) (hx : x ∈ d.closed) (v w : E N) :
    AtB d.Ω x (n+1) (fun y => Hess g y v w) := by
  obtain ⟨e,he,hX⟩ := tangent_fields hd hx n
  choose Y hY hYx hne using fun i : Fin N => hX _ (height_proj he (standard i))
  obtain ⟨c,b,hc,ht,hn,hs⟩ := resolve_directions hY he hYx
  let M (v w : E N) (y) := ∑ i, c w i y * Hess g y v (Y i y)
  let K (v w : E N) (y) := M v w y + b w y * M e v y
  let L (y) := ∑ i : Fin N, (b (standard i) y)^2
  let R (y) := ∑ i : Fin N, K (standard i) (standard i) y
  have hc' (v) (i) : AtB d.Ω x (n+1) (c v i) :=
    AtB.from_c ((hc v i).of_le (by exact_mod_cast Nat.le_succ (n+2)))
  have ht' (v) : AtB d.Ω x (n+1) (b v) :=
    AtB.from_c ((ht v).of_le (by exact_mod_cast Nat.le_succ (n+2)))
  have hM (v w) : AtB d.Ω x (n+1) (M v w) := by
    refine AtB.sum (v := fun i y => c w i y * Hess g y v (Y i y)) hd.isOpen fun i _ => ?_
    exact (hc' w i).times ((ih.hess hd hg hb hL (hY i) (hne i g hg) v) x hx) hd.isOpen
  have hK (v w) : AtB d.Ω x (n+1) (K v w) :=
    (hM v w).plus ((ht' w).times (hM e v) hd.isOpen) hd.isOpen
  have hR : AtB d.Ω x (n+1) R :=
    AtB.sum (v := fun i => K (standard i) (standard i)) hd.isOpen fun _ _ => hK _ _
  have hI : AtB d.Ω x (n+1) (fun y => (L y)⁻¹) := by
    have h : ContDiffAt ℝ (n+3:ℕ) L x := ContDiffAt.sum fun i _ => (ht (standard i)).pow 2
    exact AtB.from_c ((h.inv hn).of_le (by exact_mod_cast Nat.le_succ (n+2)))
  have heq : ∀ᶠ y in 𝓝 x, y ∈ d.Ω → ∀ a u : E N,
      Hess g y a u = K a u y + b u y * b a y * Hess g y e e := by
    filter_upwards [hs] with y hy hy' a u
    have hh (a u : E N) : Hess g y a u = M a u y + b u y * Hess g y a e := by
      simpa only [M,map_add,map_sum,map_smul,smul_eq_mul] using congrArg (Hess g y a) (hy u)
    rw [hh a u,Hess_symm (hg.1 _ (subset_closure hy')) a e,hh e a]
    unfold K
    ring
  have hN : AtB d.Ω x (n+1) (fun y => Hess g y e e) := by
    refine (((hL x hx).minus hR hd.isOpen).times hI hd.isOpen).congr hd.isOpen ?_
    have hLc : ContDiffAt ℝ (n+3:ℕ) L x := ContDiffAt.sum fun i _ => (ht (standard i)).pow 2
    filter_upwards [heq,hLc.continuousAt.eventually_ne hn] with y hy hL' hy'
    have hh : Lap g y = R y + L y * Hess g y e e := by
      unfold R L
      rw [lap_hess,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sq]; exact hy hy' _ _
    rw [hh,add_sub_cancel_left,mul_comm (L y),mul_assoc,mul_inv_cancel₀ hL',mul_one]
  refine ((hK v w).plus (((ht' w).times (ht' v) hd.isOpen).times hN hd.isOpen)
    hd.isOpen).congr hd.isOpen ?_
  exact heq.mono fun _ hy h => hy h v w

lemma Gain.step_classical (ih : Gain d n) (hd : Geometry d) (hg : ClassicalField d g)
    (ha : Bar d (n+1) (g - Lap g)) : Bar d (n+3) g := by
  have h₁ : Nice d g :=
    ⟨fun _ hx => (hg.1 _ hx).of_le (by decide),fun _ hx => hg.1 _ (subset_closure hx),hg.2⟩
  have h₂ := ih g h₁ ha.down
  have hL : Bar d (n+1) (Lap g) :=
    (h₂.down.minus ha hd).congr hd (fun y _ => by simp)
  intro x hx
  rw [AtB]
  refine ⟨h₂ x hx,(h₂ x hx).diff,fun i => ?_⟩
  rw [AtB]
  refine ⟨h₂.coord i x hx,(h₂.coord i x hx).diff,fun j => ?_⟩
  exact (ih.entries hd hg h₂ hL hx (standard j) (standard i)).congr hd.isOpen
    (Eventually.of_forall fun y hy => D_deriv (hg.1 y (subset_closure hy)) _ _)

lemma gain (hd : Geometry d) (n : ℕ) : Gain d n := by
  induction n with
  | zero => exact gain_zero hd
  | succ n ih =>
    intro g hg ha
    obtain ⟨u,hu,he,_⟩ := hg.realize hd ha
    have h₁ : EqOn u g d.Ω := fun _ hx => he (subset_closure hx)
    have h₂ : Bar d (n+1) (u - Lap u) := by
      refine ha.congr hd (fun y hy => ?_)
      rw [Pi.sub_apply,Pi.sub_apply,h₁ hy,UC.lap_congr (h₁.eventuallyEq_of_mem (hd.isOpen.mem_nhds hy))]
    exact (ih.step_classical hd hu h₂).congr hd h₁.symm

lemma S_gain (P : Base N) (n : ℕ) (z : X P) (hf : Bar P.d n (extn z)) :
    ∃ g, ClassicalField P.d g ∧ (∀ x : P.d.closed, g x = S P z x) ∧
      (∀ x : P.d.closed, g x - Lap g x = z x) ∧ Bar P.d (n+2) g := by
  obtain ⟨g,hg,he,hL,_⟩ := S_base P z (hf.mono (Nat.zero_le n)) (fun _ _ => rfl)
  have h₁ : Nice P.d g :=
    ⟨fun _ hx => (hg.1 _ hx).of_le (by decide),fun _ hx => hg.1 _ (subset_closure hx),hg.2⟩
  exact ⟨g,hg,he,hL,gain P.ok n g h₁ (hf.congr P.ok fun y hy =>
    (hL ⟨y,subset_closure hy⟩).trans (extn_eq z (subset_closure hy)).symm)⟩

end Corner.Up

