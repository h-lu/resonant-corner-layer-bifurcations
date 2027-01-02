module
public import Resonant.Annulus.Cube
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

open Physical
abbrev dataSet (p : Pulses N) (d : Data N) := p.dataAt d '' Pulse.cubeSet
abbrev directions (p : Pulses N) (d : Data N) :=
  (fun u => (p.dataAt d u).p - d.p) '' Pulse.cubeSet

lemma compact_data (hd : Geometry d) (hf : PulseFamily d D U γ ρ Y p) :
    CompactData d (dataSet p d) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨Means.mean_geometry hd (hf.2.2.1 u hu).1,rfl,rfl⟩
  · have hk : ContinuousOn d.κ d.surface := fun y hy =>
      (smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le
        (by simp))).continuousAt.norm.continuousWithinAt
    obtain ⟨z,hz,hm⟩ := hd.surface_compact.exists_isMinOn hd.2.2.2.2.1 hk
    refine ⟨d.κ z,hd.positive _ hz,?_⟩
    rintro _ ⟨u,hu,rfl⟩ y hy
    exact hm hy
  intro e he
  choose u hu heq using he
  obtain ⟨w,hw,s,hs,ht⟩ := Pulse.compact.tendsto_subseq hu
  refine ⟨s,hs,_,⟨w,hw,rfl⟩,fun k ε hε => ?_⟩
  filter_upwards [ht.eventually (hf.2.2.2.2 w hw k ε hε)] with i hi
  rw [← heq]
  refine ⟨hi (hu _),?_⟩
  change Close d k ε d.q d.q
  simp only [Close,sub_self,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  exact fun _ _ _ _ => hε

lemma Terms.bounded (q : Terms p) (d : Data N) : BoundedDirections d (directions p d) := by
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    simp only [final_mean,add_sub_cancel_left]
    exact fun _ _ => (q.smooth hu).contDiffAt
  intro k
  let M (j : Fin (k+1)) := ∑' i, weight p j i
  obtain ⟨C,hC⟩ := Finite.exists_le M
  refine ⟨max 1 (C+1),lt_max_of_lt_left one_pos,?_⟩
  rintro _ ⟨u,hu,rfl⟩ j hj x _
  simp only [final_mean,add_sub_cancel_left,sub_zero]
  exact ((q.series_bound hu j x).trans (hC ⟨j,Nat.lt_succ_of_le hj⟩)).trans_lt
    (lt_max_of_lt_right (lt_add_one C))

lemma term_move (p : Pulses N) (u w : Controls) (t : ℝ) (i : ℕ) :
    p.term (move u w t) i = p.term u i + t • p.term w i := by
  funext x
  simp only [Pulses.term,move,Pi.smul_apply,Pi.add_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma Terms.affine (q : Terms p) (hu : Box u) (hw : Box w) (t : ℝ) :
    total p (move u w t) = total p u + t • total p w := by
  funext x
  simp only [total,term_move,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [(q.summable hu x).tsum_add ((q.summable hw x).mul_left t),tsum_mul_left]

lemma Terms.line (q : Terms p) (d : Data N) (hu : Box u) (hw : Box w) (t : ℝ) :
    p.dataAt d (move u w t) = vary (p.dataAt d u) ((p.dataAt d w).p - d.p) t := by
  change d.mean (d.p + total p (move u w t)) =
    d.mean (d.p + total p u + t • (d.p + total p w - d.p))
  rw [q.affine hu hw,add_sub_cancel_left,add_assoc]

end Corner.Annulus
