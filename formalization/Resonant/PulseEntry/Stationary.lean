module
public import Resonant.PulseEntry.Weights

@[expose] public noncomputable section
namespace Corner.PulseEntry
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}

lemma covNorm_zero (d : Data N) (j : ℕ) (y : E N) : covNorm d 0 j y = 0 := by
  simp [covNorm,cov_zero]

lemma norm_germ (d : Data N) (he : p =ᶠ[𝓝 y] q) (j : ℕ) :
    covNorm d p j y = covNorm d q j y := by
  simp only [covNorm,Zoom.cov_congr d he]

lemma stationary (hp : Smooth K p) (he : ∀ t, ∀ x ∈ K, A₁ t =ᶠ[𝓝 x] p) (d : Data N) :
    FieldVariation d K A₁ 0 := by
  have hu := variation_const d hp
  refine ⟨hu.1,FiniteMean.first_congr hu.2.1 (Eventually.of_forall fun t _ hx =>
    (he t _ hx).eq_of_nhds),Eventually.of_forall fun t _ hx =>
      (hp _ hx).congr_of_eventuallyEq (he t _ hx),?_,?_⟩
  · intro k
    exact FiniteMean.first_congr (hu.2.2.2.1 k) (Eventually.of_forall fun t _ hx =>
      ((he t _ hx).iteratedFDeriv ℝ k).eq_of_nhds)
  intro hs k
  exact FiniteMean.first_congr (hu.2.2.2.2 hs k) (Eventually.of_forall fun t _ hx =>
    Zoom.cov_congr d (he t _ hx.1) _ _)

lemma stationary_bound (hp : Smooth d.surface p) (he : ∀ t, ∀ x ∈ d.surface, A₁ t =ᶠ[𝓝 x] p)
    (hy : y ∈ d.surface) (hb : covNorm d p j y ≤ b) :
    LineField d d.surface A₁ (fun f => covNorm d f j y) b := by
  have hh : 0 ≤ covNorm d p j y := Real.sqrt_nonneg _
  exact ⟨fun x hx => (hp x hx).congr_of_eventuallyEq (he 0 x hx),
    (norm_germ d (he 0 y hy) _).trans_le hb,0,stationary hp he _,
    (covNorm_zero _ _ _).trans_le (hh.trans hb)⟩

def jet (d : Data N) (W : Coeff N) (U : Family N) (l : ℕ) : TraceFn N :=
  fun z => jetError d U W l z.1 z.2.1 z.2.2

def readJet (d : Data N) (W : Coeff N) (U : Family N) (l i k : ℕ) (h s : ℝ) :=
  sectionAt (fastAt k (logAt i (jet d W U l))) h s

lemma read_germ {d' : Data N} (he : jet d W U l =ᶠ[𝓝 (h,y,s)] jet d' W V l) (i k : ℕ) :
    readJet d W U l i k h s =ᶠ[𝓝 y] readJet d' W V l i k h s := by
  have hc : ContinuousAt (fun z : E N => (h,z,s)) y :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [hc.eventually he.eventuallyEq_nhds] with z hz
  have ht : ContinuousAt (fun w : ℝ × ℝ => (w.1,z,w.2)) (h,s) :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  exact fast_log_congr (G := jet d W U l) (F := jet d' W V l) (hz.comp_tendsto ht.tendsto) i k

lemma short (hd : Geometry d) : ∀ᶠ h in 𝓝[>] (0:ℝ), Real.sqrt h < d.r₀ := by
  have hh : Real.sqrt 0 < d.r₀ := by simpa using hd.tube.1
  exact (Real.continuous_sqrt.continuousAt.eventually (gt_mem_nhds hh)).filter_mono
    nhdsWithin_le_nhds


end Corner.PulseEntry
