module
public import Resonant.Roam.Center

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


lemma View.cov_limit (V : View l P d a h y) (hg : ∀ k, Germ l a y k A f) (n : ℕ) :
    Tendsto (fun i => covNorm (P i) (A i) n (a i)) l (𝓝 (covNorm d f n y)) := by
  have hp : Projecting l a y (fun i => Function.uncurry (project (P i)))
      (Function.uncurry (project d)) := by
    intro v e he n
    have hi := Germ.id (n := n) (V.tend.prodMk_nhds he)
    have hl := hi.linear (ContinuousLinearMap.fst ℝ _ _)
    have hp := hi.linear (ContinuousLinearMap.snd ℝ _ _)
    have hk := (hl.follow (V.frame n)).point hp
    let π (w : E N × E N) := w.2 - (inner ℝ w.1 w.2) • w.1
    have H : ContDiff ℝ ∞ π :=
      contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)
    exact hk.follow (Germ.fixed (m₀ := π) hk.val
      (.of_forall fun _ => H.contDiffAt) H.contDiffAt)
  unfold covNorm
  apply Tendsto.sqrt
  apply tendsto_finsetSum
  intro I _
  have ht := (ten_germ V.tend hp hg (tendsto_const_nhds (x := fun j : Fin n =>
    EuclideanSpace.single (I j) (1:ℝ))) 0).val
  simp only [ten_cov] at ht
  exact ht.pow 2

lemma View.root_germ (V : View l P d a h y) (n : ℕ) :
    Germ l a y n (fun i => Zoom.root (P i)) (Zoom.root d) := by
  let G (z : E N) := ‖z‖ ^ (1/3:ℝ)
  have hg (z : E N) (hz : 0 < ‖z‖) : ContDiffAt ℝ ∞ G z :=
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp hz)).rpow_const_of_ne hz.ne'
  obtain ⟨_,_,H⟩ := V.flow.charts
  have h := track_grad H (V.center.mono fun _ hi => hi.1) V.tend V.base.1 n
  exact germ_of_tracks ((Mobile.Tracks.fixed (hg _ (H.limit.positive _ V.base)) h.value n
    (V.center.mono fun i hi => hg _ ((H.valid i).positive _ hi))).comp h)

lemma View.core_germ (V : View U P d a h y) (hv : Calibrated v)
    (hl : ∀ᶠ i in U, Label (P i) (Λ i)) (c : ι → ℝ) :
    ∃ f, ∀ n, Germ U a y n (fun i => core v (P i) (Λ i) (c i)) f := by
  obtain ⟨D,_,ha⟩ := V.choose_label Λ
  let W : Line := if y ∈ D then v.lower else v.upper
  have hm : Matched W := by
    dsimp only [W]
    split
    · exact hv.lower
    · exact hv.upper
  have hp : 0 < Zoom.root d y := Real.rpow_pos_of_pos (V.flow.geom.positive _ V.base) _
  have hV := hv.laws.2.2.2.1 W hm
  obtain ⟨T,hT⟩ := limit_remainder hV.1 hV.2.2.2 c (V.root_germ 0).val hp
  refine ⟨fun x => Zoom.root d x*(Zoom.root d x*T (Zoom.root d x)),fun n => ?_⟩
  have H := V.root_germ n
  have h := H.smul (H.smul (H.follow (hT n)))
  apply h.congr _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [ha,hl,V.center] with i hi hl hc
  exact (core_eq (V.flow.valid i) hc hl v).mono fun _ h => by
    simpa only [W,hi,smul_eq_mul] using (h (c i)).symm

lemma core_bound (hs : SmoothCompactData S) (hv : Calibrated v) (j : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, ∀ s,
      covNorm d (core v d D s) j y ≤ C := by
  by_contra! h
  choose P hp L hl a ha c hc using fun n : ℕ => h (n+1) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨σ,hσ,d,H⟩ := flow hs hp
  have hs' : Tendsto σ U atTop := hσ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have h₀ : ∀ᶠ i in U, (a ∘ σ) i ∈ ((P ∘ σ) i).surface := Eventually.of_forall fun _ => ha _
  obtain ⟨y,hy,ht⟩ := H.surface h₀
  have h₁ : Tendsto (fun i => ((σ i:ℝ)+1)⁻¹) U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_atTop_add_const_right (U : Filter ℕ) (1:ℝ)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hs')).inv_tendsto_atTop,
      .of_forall fun _ => show (0:ℝ) < _ by positivity⟩
  have V : View U (P ∘ σ) d (a ∘ σ) (fun i => ((σ i:ℝ)+1)⁻¹) y := ⟨H,h₀,ht,hy,h₁⟩
  obtain ⟨f,hf⟩ := V.core_germ (Λ := L ∘ σ) hv (.of_forall fun _ => hl _) (c ∘ σ)
  obtain ⟨C,hC⟩ := limited (V.cov_limit hf j)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs'
  obtain ⟨i,hi,he⟩ := (hC.and (hn.eventually (eventually_ge_atTop C))).exists
  exact (hc (σ i)).not_ge ((le_abs_self _).trans (hi.trans
    (he.trans (le_add_of_nonneg_right zero_le_one))))

end Corner.Roam
