module
public import Resonant.Coast.Compact

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

lemma foot_same (hd : Geometry d) (hx : x ∈ frontier d.Ω) : foot d x = x :=
  congrArg Prod.fst (coords_base hd hx)

structure Region (d : Data N) (A : Set (E N)) (r : ℝ) : Prop where
  compact : IsCompact A
  pos : 0 < r
  smooth : ∀ z ∈ A, ContDiffAt ℝ ∞ (foot d) z
  near : ∀ x ∈ frontier d.Ω, closedBall x r ⊆ A

lemma region (hd : Geometry d) : ∃ A r, Region d A r := by
  obtain ⟨r,hr⟩ := wall_exists hd
  let A := (fun v : E N × E N => v.1 + v.2) ''
    (frontier d.Ω ×ˢ closedBall (0:E N) (r/2))
  refine ⟨A,r/2,((wall_compact hd).prod (isCompact_closedBall ..)).image
    (continuous_fst.add continuous_snd),half_pos hr.pos,?_,?_⟩
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    refine (hr.regular hd ((infDist_le_dist_of_mem hx).trans_lt ?_)).1.fst
    change dist (x+y) x < r
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hr.pos)
  intro x hx z hz
  exact ⟨(x,z-x),⟨hx,mem_closedBall_zero_iff.mpr (by rw [← dist_eq_norm]; exact hz)⟩,
    by simp⟩

variable {A : Set (E N)}

lemma foot_moves (M : Motion atTop B d P Q) (H : Region d A r)
    (hx : ∀ i, X i ∈ A) (hx' : x ∈ A) (ht : Tendsto X atTop (𝓝 x)) (n : ℕ) :
    Tracks atTop X x n (fun i => P i ∘ foot d) (foot d) := by
  have hf := Tracks.fixed (H.smooth _ hx') ht n (Eventually.of_forall fun i => H.smooth _ (hx i))
  exact (M.direct (Eventually.of_forall fun i => frontier_subset_closure
    (foot_info M.limit (X i)).1) hf.value n).comp hf

lemma hess_bound (M : Motion atTop B d P Q) (H : Region d A r) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ z ∈ A, ‖iteratedFDeriv ℝ 2 (P i ∘ foot d) z‖ ≤ C := by
  apply bounded H.compact
  intro σ hσ X x hx hx' ht
  exact ⟨_,((foot_moves (M.reindex hσ) H hx hx' ht 2).atOrder _ le_rfl).norm⟩

lemma closeness (M : Motion atTop B d P Q) (H : Region d A r) :
    ∀ᶠ i in atTop, ∀ z ∈ A, ‖fderiv ℝ (P i ∘ foot d - foot d) z‖ ≤ 1/2 := by
  apply uniform H.compact
  intro σ hσ X x hx hx' ht
  have h₁ := foot_moves (M.reindex hσ) H hx hx' ht 1
  have h₂ := Tracks.fixed (H.smooth _ hx') ht 1 (Eventually.of_forall fun i => H.smooth _ (hx i))
  have hh := (h₁.diff.value.sub h₂.diff.value).norm
  rw [sub_self,norm_zero] at hh
  filter_upwards [hh.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2)),h₁.there,h₂.there]
    with i hi hi' hj
  erw [fderiv_sub (hi'.differentiableAt (by simp)) (hj.differentiableAt (by simp))]
  exact hi

end Corner.Coast
