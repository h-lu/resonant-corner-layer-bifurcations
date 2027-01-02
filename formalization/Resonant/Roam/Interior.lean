module
public import Resonant.Roam.Bend

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


lemma Flow.interior (H : Flow l P d) (hx : x ∈ d.Ω) :
    ∃ ε > 0, ∀ᶠ i in l, ball x ε ⊆ (P i).Ω := by
  obtain ⟨Φ,Ψ,M⟩ := H.charts
  obtain ⟨δ,hδ,hb⟩ := isOpen_iff.mp M.limit.isOpen x hx
  have ht : Tendsto (fun i => Φ i x) l (𝓝 x) :=
    (M.direct (X := fun _ => x) (.of_forall fun _ => subset_closure hx) tendsto_const_nhds 0).value
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [M.converge 0 _ (half_pos hδ),ht.eventually (ball_mem_nhds _ (half_pos hδ))]
    with i hi hp
  have he (z : E N) (hz : z ∈ ball x (δ/2)) (hc : z ∈ (P i).closed) : z ∈ (P i).Ω := by
    obtain ⟨_,hm,hr⟩ := (M.coord i).backward _ hc
    have hl := hi.1 0 le_rfl _ hm
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply,id_eq,hr,← dist_eq_norm,dist_comm] at hl
    have hs : Ψ i z ∈ ball x δ := mem_ball.mpr ((dist_triangle _ z _).trans_lt
      ((add_lt_add hl (mem_ball.mp hz)).trans_eq (add_halves δ)))
    exact hr ▸ (M.coord i).maps (hb hs)
  have hu : ball x (δ/2) ⊆ (P i).Ω ∪ ((P i).closed)ᶜ := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun hc => he z hz (not_not.mp hc)
  intro z hz
  by_contra hn
  obtain ⟨w,_,hw,hc⟩ := (convex_ball x (δ/2)).isPreconnected _ _
    (M.valid i).isOpen isClosed_closure.isOpen_compl hu
    ⟨Φ i x,hp,(M.coord i).maps hx⟩ ⟨z,hz,fun hc => hn (he z hz hc)⟩
  exact hc (subset_closure hw)

lemma Flow.window (H : Flow l P d) (hh : Tendsto h l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 x))
    (hx : x ∈ d.Ω) : Window l P a h := by
  obtain ⟨δ,hδ,hb⟩ := H.interior hx
  refine ⟨H.stream,hh,fun R => ?_⟩
  have ht : Tendsto (fun i => ‖h i‖ * R + dist (a i) x) l (𝓝 0) := by
    simpa using ((hh.mono_right nhdsWithin_le_nhds).norm.mul_const R).add
      (ha.dist (tendsto_const_nhds (x := x)))
  filter_upwards [ht.eventually (Iio_mem_nhds hδ),hb] with i hi hm z hz
  apply hm
  rw [mem_ball]
  refine (dist_triangle _ (a i) _).trans_lt (lt_of_le_of_lt ?_ hi)
  rw [dist_eq_norm (a i + _),add_sub_cancel_left,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) le_rfl

lemma View.tube_window (V : View l P d a h y) (hr : Tendsto r l (𝓝 s))
    (hs : |s| ≤ d.r₀) : Window l P (fun i => (P i).atR (a i) (r i)) h := by
  obtain ⟨T⟩ := collar V.flow.geom
  have hi : d.atR y s ∈ d.Ω :=
    (T.local_info _ ((infDist_le_dist_of_mem V.base).trans_lt (by
      rw [tube_distance V.flow.geom V.base]; exact hs.trans_lt T.radius))).1
  exact V.flow.window V.small (V.tend.add (hr.smul V.normal)) hi

end Corner.Roam
