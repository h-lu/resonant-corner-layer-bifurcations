module
public import Resonant.Shore.Average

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


lemma constant {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ℕ → Z} {z : Z} {b : ℕ → W} {w : W}
    (hb : Tendsto b atTop (𝓝 w)) (k : ℕ) :
    Tracks atTop a z k (fun i _ => b i) (fun _ => w) := by
  refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
  intro j _
  by_cases h : j = 0
  · subst j
    exact (continuousMultilinearCurryFin0 ℝ Z W).symm.continuous.continuousAt.tendsto.comp hb
  simp only [iteratedFDeriv_const_of_ne h]
  exact tendsto_const_nhds

def integrand (T : Collar d) (z : E N × ℝ) := radial d (T.π z.1) (z.2*T.ρ z.1)

lemma ratio_eq (T : Collar d) : ratio T = mean (integrand T) := by
  funext x
  simp only [mean,integrand,RefBuild.ratio,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← integral_subtype measurableSet_Icc]

lemma integrand_smooth (hd : Geometry d) (hx : x ∈ region T) : SmoothSlice (integrand T) x := by
  let g := fun z : E N × ℝ => radial d (T.π z.1) (z.2*T.ρ z.1)
  have hs : ContDiffOn ℝ ∞ g (cylinder T) := by
    intro z hz
    have hp := (T.local_info z.1 hz.1).2.2.1
    exact ((radial_smooth hd (foot_mem hz.1) hz.2).comp
      (f := fun p : E N × ℝ => (T.π p.1,p.2*T.ρ p.1)) z
      ((hp.comp (f := Prod.fst) z contDiffAt_fst).prodMk
        (contDiffAt_snd.mul ((coord_smooth T _ hz.1).comp
          (f := Prod.fst) z contDiffAt_fst)))).contDiffWithinAt
  exact ⟨region T,region_open T,hx,cylinder T,cylinder_open T,
    fun _ hz => cylinder_mem hz.1 hz.2,hs⟩

namespace Path
variable {M : Motion atTop B d P Q} (H : Path M L T X x)
include H

lemma reindex {σ : ℕ → ℕ} (ht : Tendsto σ atTop atTop) :
    Path (M.reindex ht) (fun i => L (σ i)) T (X ∘ σ) x :=
  ⟨fun _ => H.local_mem _,H.limit_mem,H.foot.comp ht,H.length.comp ht⟩

lemma segment (hu : ∀ i, u i ∈ unitI) (hs : s ∈ unitI) (ht : Tendsto u atTop (𝓝 s)) (k : ℕ) :
    Tracks atTop X x k (fun i y => integrand (L i) (y,u i))
      (fun y => integrand T (y,s)) := by
  let F (i) (y : E N) := (B i).atR ((L i).π y) (u i*(L i).ρ y)
  let f (y : E N) := d.atR (T.π y) (s*T.ρ y)
  have hv : Tracks atTop X x k F f := by
    have hr := (constant ht k).mul (H.signed k)
    have hn := (hr.pair (H.normal k)).map (v := fun z : ℝ × E N => z.1 • z.2)
      (contDiff_fst.smul contDiff_snd)
    exact ((H.point k).pair hn).map (v := fun z : E N × E N => z.1 + z.2)
      (contDiff_fst.add contDiff_snd)
  have hcl (i) : F i (X i) ∈ (B i).closed := subset_closure
    ((L i).local_info _ (atR_mem (M.valid i) (foot_mem (H.local_mem i))
      (cylinder_mem (H.local_mem i) (hu i)).2)).1
  have hcl' : f x ∈ d.closed := subset_closure
    (T.local_info _ (atR_mem M.limit (foot_mem H.limit_mem) (cylinder_mem H.limit_mem hs).2)).1
  have hq := Roam.track_gap M (.of_forall hcl) hv.value hcl' (k+1)
  exact (hq.diff.comp hv).apply (H.normal k)

lemma ratio_tracks (k : ℕ) : Tracks atTop X x k (fun i => ratio (L i)) (ratio T) := by
  simp_rw [ratio_eq]
  refine mean_tracks (fun i => integrand_smooth (M.valid i) (H.local_mem i))
    (integrand_smooth M.limit H.limit_mem) ?_
  intro σ hσ u s hu hs ht
  exact (H.reindex hσ).segment hu hs ht k

lemma scale_tracks (k : ℕ) : Tracks atTop X x k (fun i => cubeScale (L i)) (cubeScale T) := by
  have hr := H.ratio_tracks k
  have hh (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ (fun z : ℝ => z^(1/3:ℝ)) t :=
    contDiffAt_id.rpow_const_of_ne ht.ne'
  exact (Tracks.fixed (hh _ ((ratio_pos M.limit T).2 _ H.limit_mem)) hr.value k
    (.of_forall fun i => hh _ ((ratio_pos (M.valid i) (L i)).2 _ (H.local_mem i)))).comp hr

end Path

end Corner.Shore
