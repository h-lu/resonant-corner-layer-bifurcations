module
public import Corner.Uniform
public import Resonant.Locality.Result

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

lemma chart_id (he : e.Ω = d.Ω) : DomainChart d e id := by
  have hc : e.closed = d.closed := congrArg closure he
  exact ⟨id,fun x hx => ⟨contDiffAt_id,hc.symm ▸ hx,rfl⟩,
    fun x hx => ⟨contDiffAt_id,hc ▸ hx,rfl⟩,fun _ hx => he.symm ▸ hx,fun _ hx => he ▸ hx⟩

lemma close_domain (he : e.Ω = d.Ω) (h : Close d k ε f g) : Close e k ε f g := by
  intro j hj x hx
  rw [show e.closed = d.closed from congrArg closure he] at hx
  exact h j hj x hx

lemma fixed_compact (hs : CompactData d S) : SmoothCompactData S := by
  obtain ⟨hs,⟨c,hc,hκ⟩,hp⟩ := hs
  refine ⟨fun _ ha => (hs _ ha).1,?_,?_⟩
  · by_cases he : S.Nonempty
    · obtain ⟨e,he⟩ := he
      have hr : 0 < d.r₀ := (hs _ he).2.2 ▸ (hs _ he).1.tube.1
      exact ⟨min c d.r₀,lt_min hc hr,fun a ha =>
        ⟨(min_le_right ..).trans_eq (hs _ ha).2.2.symm,
          fun _ hy => (min_le_left ..).trans (hκ _ ha _ hy)⟩⟩
    exact ⟨1,one_pos,fun _ ha => (he ⟨_,ha⟩).elim⟩
  intro u hu
  obtain ⟨σ,hσ,e,he,h⟩ := hp u hu
  have hΩ := (hs _ he).2.1
  refine ⟨σ,hσ,e,he,fun _ => id,fun i =>
    chart_id (((hs _ (hu (σ i))).2.1).trans hΩ.symm),?_,?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (hs _ he).2.2.trans (hs _ (hu (σ i))).2.2.symm)
  intro k ε hε
  filter_upwards [h k ε hε] with i hi
  exact ⟨fun j _ x _ => by simp [hε],close_domain hΩ hi.1,close_domain hΩ hi.2⟩

lemma fixed_directions {W : Set (Field N)} (hs : CompactData d S)
    (hy : BoundedDirections d W) : UniformDirections S (fun _ => W) := by
  refine ⟨fun e he g hg => ?_,fun k => ?_⟩
  · rw [show e.closed = d.closed from congrArg closure (hs.1 _ he).2.1]
    exact hy.1 _ hg
  obtain ⟨C,hC,h⟩ := hy.2 k
  exact ⟨C,hC,fun _ he _ hg => close_domain (hs.1 _ he).2.1 (h _ hg)⟩

lemma fixed_of_moving {W : Set (Field N)} (hs : CompactData d S) (hy : BoundedDirections d W)
    (h : ∀ S : Set (Data N), SmoothCompactData S → ∀ Y, UniformDirections S Y →
      CompactReferences v S Y) : CompactReferences v S (fun _ => W) :=
  h S (fixed_compact hs) _ (fixed_directions hs hy)


end Corner.Mobile
