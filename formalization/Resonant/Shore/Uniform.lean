module
public import Resonant.Shore.Select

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
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


lemma signed_bounds (hs : SmoothCompactData S) (k : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d,
      ‖iteratedFDeriv ℝ k T.ρ x‖ ≤ C :=
  band_bound (F := fun _ T x => ‖iteratedFDeriv ℝ k T.ρ x‖) hs
    (fun H => ((H.signed k).atOrder k le_rfl).norm)

lemma projection_bounds (hs : SmoothCompactData S) (k : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d,
      ‖iteratedFDeriv ℝ k T.π x‖ ≤ C :=
  band_bound (F := fun _ T x => ‖iteratedFDeriv ℝ k T.π x‖) hs
    (fun H => ((H.point k).atOrder k le_rfl).norm)

lemma ratio_bounds (hs : SmoothCompactData S) (k : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d,
      ‖iteratedFDeriv ℝ k (RefBuild.ratio T) x‖ ≤ C :=
  band_bound (F := fun _ T x => ‖iteratedFDeriv ℝ k (RefBuild.ratio T) x‖) hs
    (fun H => ((H.ratio_tracks k).atOrder k le_rfl).norm)

lemma scale_bounds (hs : SmoothCompactData S) (k : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d,
      ‖iteratedFDeriv ℝ k (cubeScale T) x‖ ≤ C :=
  band_bound (F := fun _ T x => ‖iteratedFDeriv ℝ k (cubeScale T) x‖) hs
    (fun H => ((H.scale_tracks k).atOrder k le_rfl).norm)

lemma scale_lower (hs : SmoothCompactData S) :
    ∃ c > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d, c ≤ cubeScale T x := by
  have h : ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d, (cubeScale T x)⁻¹ ≤ C := by
    apply band_bound (F := fun _ T x => (cubeScale T x)⁻¹) hs
    intro B d P Q L T X x M H
    exact (H.scale_tracks 0).value.inv₀ ((scale_pos M.limit T).2 _ H.limit_mem).ne'
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C⁻¹,inv_pos.mpr hC,fun d hd T x hx => ?_⟩
  have hp := (scale_pos (hs.1 _ hd) T).2 x (hx.2.trans_lt T.radius)
  exact (inv_le_comm₀ hC hp).mpr (h _ hd T _ hx)

lemma normal_bounds (hs : SmoothCompactData S) (k : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.surface, ‖iteratedFDeriv ℝ k d.normal x‖ ≤ C := by
  by_contra! hn
  choose B hb X hx hu using fun i : ℕ => hn (i+1) (by positivity)
  obtain ⟨σ,hσ,d,_,P,Q,M,W,x,hw',hw,ht,he⟩ := Mobile.select hs hb (X := X)
    (fun i => (hx i).1)
  have h₁ : Tendsto (X ∘ σ) atTop (𝓝 x) :=
    (M.direct (.of_forall hw) ht 0).value.congr' (.of_forall he)
  have h₂ : x ∈ d.surface := by
    refine ⟨hw',tendsto_nhds_unique (M.gap (.of_forall hw) ht hw' 0).value ?_⟩
    exact tendsto_const_nhds.congr' (.of_forall fun i => by
      dsimp only; rw [he]; exact (hx _).2.symm)
  have ha := ((Roam.track_normal M (.of_forall fun _ => hx _) h₁ h₂ k).atOrder k le_rfl).norm
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  obtain ⟨i,hi,hg⟩ := ((ha.eventually (Iio_mem_nhds (lt_add_one _))).and
    (ht'.eventually (eventually_ge_atTop ‖iteratedFDeriv ℝ k d.normal x‖))).exists
  exact (hu (σ i)).not_ge (le_trans (le_of_lt hi) (add_le_add_left hg 1))

end Corner.Shore
