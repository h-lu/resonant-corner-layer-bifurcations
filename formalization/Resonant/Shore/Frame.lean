module
public import Resonant.Shore.Foot

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


variable {ι : Type} {l : Filter ι} {F : ι → Field N} {b : ι → E N} {u : ι → ℝ}

lemma invertible {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {L : Z →L[ℝ] Z} (h : Function.Injective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
      (f := L.toLinearMap)).mp h)),rfl⟩

lemma frame_tracks (hx : Tendsto b l (𝓝 x)) (ht : Tendsto u l (𝓝 t))
    (hp : Tracks l b x (k+1) F p) (hn : gradient p x ≠ 0) :
    Tracks l (fun i => (b i,u i)) (x,t) k (fun i => frame (F i)) (frame p) := by
  let G (z : E N) := -(‖z‖⁻¹ • z)
  have hg (z : E N) (hz : z ≠ 0) : ContDiffAt ℝ ∞ G z :=
    (((contDiffAt_id.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id).neg
  have hd : Tracks l b x k (fun i => gradient (F i)) (gradient p) :=
    hp.diff.map (InnerProductSpace.toDual ℝ (E N)).symm.contDiff
  have hi : Tracks l b x k (fun i => into (F i)) (into p) :=
    (Tracks.fixed (hg _ hn) hd.value k
      ((hd.value.eventually (isOpen_ne.mem_nhds hn)).mono fun _ he => hg _ he)).comp hd
  have hh := hx.prodMk_nhds ht
  have h₁ := Tracks.fixed contDiffAt_fst hh k (.of_forall fun _ => contDiffAt_fst)
  have h₂ := Tracks.fixed contDiffAt_snd hh k (.of_forall fun _ => contDiffAt_snd)
  have hs := (h₂.pair (hi.comp h₁)).map (v := fun z : ℝ × E N => z.1 • z.2)
    (contDiff_fst.smul contDiff_snd)
  have hf := (h₁.pair hs).map (v := fun z : E N × E N => z.1 + z.2)
    (contDiff_fst.add contDiff_snd)
  exact hf.pair ((hp.down (Nat.le_succ k)).comp h₁)

def Regular (d : Data N) (x : E N) (t : ℝ) :=
  ∃ p : Field N, Defines d p x ∧ ContDiffAt ℝ ∞ p x ∧
    Function.Injective (fderiv ℝ (frame p) (x,t))

lemma frame_regular (M : Motion atTop B d P Q) (hx : ∀ i, X i ∈ frontier d.Ω)
    (hx' : x ∈ frontier d.Ω) (ht : Tendsto X atTop (𝓝 x))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Regular (B i) (P i (X i)) (s i) := by
  obtain ⟨p,hr,_⟩ := Coast.fixed M.limit
  have hp := hr.edge _ hx'
  have hf := hr.smooth _ (frontier_subset_closure hx')
  have hh := invertible (frame_base hp hf)
  have ht' := (M.direct (.of_forall fun i => frontier_subset_closure (hx i)) ht 0).value
  have hg := Coast.pulled M hr.smooth (fun i => frontier_subset_closure (hx i))
    (frontier_subset_closure hx') ht 2
  have hu := (frame_tracks ht' hs hg hp.nz).diff.value
  filter_upwards [hu.eventually hh.eventually_nhds] with i hi
  have hy := edge_map (M.coord i) M.limit (M.valid i) (hx i)
  have he := pull_defining (M.coord i) M.limit (M.valid i) hr
  refine ⟨p ∘ Q i,he.edge _ hy,he.smooth _ (frontier_subset_closure hy),?_⟩
  exact hi.injective

end Corner.Shore
