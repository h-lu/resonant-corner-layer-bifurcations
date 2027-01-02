module
public import Resonant.Mobile.Select

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside

lemma both_signs (hd : Geometry d) (hy : y ∈ d.surface) (hr : 0 < r) :
    ∃ z ∈ ball y r, ∃ w ∈ ball y r, d.q z < 0 ∧ 0 < d.q w := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hr hd.tube.1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hb (s : ℝ) (hs : |s| = t) : d.atR y s ∈ ball y r ∧
      (0 < s ↔ 0 < d.q (d.atR y s)) := by
    have he : dist (d.atR y s) y = t := (tube_distance hd hy s).trans hs
    have hx : infDist (d.atR y s) d.surface < T.R :=
      (infDist_le_dist_of_mem hy).trans_lt (he.trans_lt (h₂.trans T.radius))
    have hi := (T.local_info _ hx).2.2.2.2.2.2.2
    rw [(T.inverse _ hy _ (hs.trans_lt (h₂.trans T.radius))).1] at hi
    exact ⟨mem_ball.mpr (he.trans_lt h₁),hi⟩
  have hn : |-t| = t := by rw [abs_neg,abs_of_pos ht]
  have h₃ := hb _ hn
  have h₄ := hb _ (abs_of_pos ht)
  exact ⟨_,h₃.1,_,h₄.1,lt_of_le_of_ne (le_of_not_gt (fun h => (not_lt.mpr
    (neg_nonpos.mpr ht.le)) (h₃.2.mpr h))) (T.away hd hy (hn.trans_lt h₂) (neg_ne_zero.mpr ht.ne')),
    h₄.2.mp ht⟩

lemma ball_inside (hd : Geometry d) (hy : y ∈ d.surface) (hr : r < d.r₀) :
    closedBall y r ⊆ d.Ω := by
  obtain ⟨T⟩ := collar hd
  exact fun _ hx => (T.local_info _ ((infDist_le_dist_of_mem hy).trans_lt
    ((mem_closedBall.mp hx).trans_lt (hr.trans T.radius)))).1

lemma Motion.near_surface (M : Motion l B d P Q) (hy : y ∈ d.surface) (hr : 0 < r) :
    ∀ᶠ i in l, ∃ z ∈ (B i).surface, dist z y < r := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr M.limit.tube.1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  have hb : ball y a ⊆ d.closed :=
    ball_subset_closedBall.trans ((ball_inside M.limit hy h₂).trans subset_closure)
  obtain ⟨z,hz,w,hw,hn,hp⟩ := both_signs M.limit hy ha
  have ht {u} (hu : u ∈ ball y a) : Tendsto (fun i => (B i).q (P i u)) l (𝓝 (d.q u)) :=
    (M.gap (X := fun _ => u) (Eventually.of_forall fun _ => hb hu)
      tendsto_const_nhds (hb hu) 0).value
  filter_upwards [(ht hz).eventually (gt_mem_nhds hn),(ht hw).eventually (lt_mem_nhds hp),
    M.converge 0 (r-a) (sub_pos.mpr h₁)] with i hi he hc
  have hq : ContinuousOn ((B i).q ∘ P i) (ball y a) := by
    intro u hu
    have hd := (M.coord i).forward u (hb hu)
    exact (((M.valid i).gap_smooth _ hd.2.1).comp u hd.1).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hz'⟩ := (convex_ball y a).isPreconnected.intermediate_value hz hw hq
    (show (0:ℝ) ∈ Icc ((B i).q (P i z)) ((B i).q (P i w)) from ⟨hi.le,he.le⟩)
  refine ⟨_,⟨((M.coord i).forward u (hb hu)).2.1,hz'⟩,?_⟩
  have hu' := hc.1 0 le_rfl u (hb hu)
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply,id_eq,← dist_eq_norm] at hu'
  linarith [mem_ball.mp hu,dist_triangle (P i u) u y]


lemma away (hs : SmoothCompactData S) (hr : 0 < r) :
    ∃ c > 0, ∀ d ∈ S, ∀ x ∈ d.closed, |d.q x| ≤ c → infDist x d.surface < r := by
  by_contra! hn
  obtain ⟨a,ha,h⟩ := exists_seq_forall_of_frequently
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).mono fun c hc => hn c hc).frequently
  choose B hB X hX hq hd using h
  obtain ⟨σ,hσ,d,hd',P,Q,M,W,x,hx,hw,ht,hp⟩ := select hs hB hX
  have h₀ := (ha.mono_right nhdsWithin_le_nhds).comp hσ.tendsto_atTop
  have ht' := (M.direct (Eventually.of_forall hw) ht 0).value
  have he := (M.gap (Eventually.of_forall hw) ht hx 0).value
  have hy : x ∈ d.surface := by
    refine ⟨hx,tendsto_nhds_unique he (squeeze_zero_norm (fun i => ?_) h₀)⟩
    rw [hp,Real.norm_eq_abs]
    exact hq _
  obtain ⟨i,⟨z,hz,hz'⟩,hi⟩ :=
    ((M.near_surface hy (half_pos hr)).and
      (ht'.eventually (ball_mem_nhds x (half_pos hr)))).exists
  have ht'' : dist (X (σ i)) x < r/2 := by rw [← hp]; exact hi
  have hb := (hd (σ i)).trans (infDist_le_dist_of_mem (x := X (σ i)) hz)
  linarith [dist_triangle_right (X (σ i)) z x]

end Corner.Mobile
