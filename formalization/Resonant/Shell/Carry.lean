module
public import Resonant.Shell.Center

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

lemma bridge_move (hb : Bridge v B B' D U V U V univ a) (ha : a ≤ 1/2)
    (hh : Down H) (hc : 0 < c) (hp : 0 < P) (hp' : P < L) (hq : Q < A) (hA : 0 < A)
    (hz : Center B.d U H J P Q c) :
    Isolated B'.d V H L A 2 ∧
      ∀ᶠ i in atTop, Count B'.d (H i) (V (H i)) (Iio (-(H i^L))) (J i) := by
  obtain ⟨T,hT,hT'⟩ := exists_between hp'
  obtain ⟨Y,hY⟩ := positioned hb.left.ref.1 hh hc hT hz
  have hf : SeqFlat H (fun _ => 0) := by
    intro k _
    refine ⟨1,one_pos,Eventually.of_forall fun i => ?_⟩
    simpa using Real.rpow_nonneg (hh.1 i).le k
  obtain ⟨h₁,h₂⟩ := hb.carry ha hh (hp.trans hT) hf hY
  have ht : ∀ᶠ i in atTop, ∃ ψ, Anchor B' V (H i) L A (J i) (other B' V H J i) ψ := by
    filter_upwards [h₂,power_margin hh hT' (show (0:ℝ) < 3/2 by norm_num),
      power_margin hh hq (show (0:ℝ) < 3/2 by norm_num),small (flat_centers hh h₁) L
        (show (0:ℝ) < 1/8 by norm_num)] with i hi hl hq' hsmall
    obtain ⟨hm,hg,ψ,hψ,hu⟩ := hi
    refine ⟨ψ,hm.reg,rfl,hψ,?_,fun j hj => hl.trans (hg j hj),hq'.trans hu⟩
    rw [Real.norm_eq_abs] at hsmall
    exact hsmall.trans_le (by change 1/8 * H i^L ≤ H i^L/8; ring_nf; exact le_rfl)
  refine ⟨⟨hh,hp.trans hp',hA,_,h₁,?_⟩,ht.mono fun _ hi => hi.choose_spec.count⟩
  filter_upwards [ht] with i hi
  obtain ⟨ψ,hm⟩ := hi
  refine ⟨ψ,hm.mode,hm.separated.1,fun b h hn => ?_,hm.lower⟩
  obtain ⟨j,rfl⟩ := hm.reg.occurs h
  exact hm.gap j (fun he => hn (he ▸ hm.value))

theorem transfer_center (hv : Calibrated v) (hl : Linked v d e D U V)
    (hh : Down H) (hc : 0 < c) (hp : 0 < P) (hp' : P < L) (hq : Q < A) (hA : 0 < A)
    (hz : Center d U H J P Q c) :
    Isolated e V H L A 2 ∧
      ∀ᶠ i in atTop, Count e (H i) (V (H i)) (Iio (-(H i^L))) (J i) := by
  obtain ⟨a,ha,hb⟩ := Linked.bridge (B := ⟨d,hl.left⟩) (B' := ⟨e,hl.right⟩) hl hv
  exact bridge_move hb ha hh hc hp hp' hq hA hz

end Corner.Shell
