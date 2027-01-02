module
public import Resonant.RankOne.Spectrum
public import Resonant.LogBounds.Restriction

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

open LogBounds

def joint (B : Base N) (F : Family N) (t : ℝ) :=
  ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)

lemma joint.rep (hs : joint B F t) : Realizes B (F t) (ref B F t) :=
  Away.trace_eq _ (fun _ hx => joint_slice (hs _ hx))

lemma repr (hs : ∀ᶠ u in 𝓝 t, joint B F u) : RepresentsFamily B t F (ref B F) :=
  hs.mono fun _ hu x => ⟨hu _ x.2,hu.rep x⟩

lemma joint_pair (hs : ContDiffAt ℝ ∞ (ref B F) t) :
    ContDiffAt ℝ ∞ (fun s => pair B (ref B F s)) t :=
  RankOne.post (B := B) (W := X B →L[ℝ] ℝ) (pair B) hs

def observe (B : Base N) (F U : Family N) (t : ℝ) :=
  Pairing B.d (F t) (U t)

lemma obs_reg (hs : ∀ᶠ u in 𝓝 t, joint B F u ∧ joint B U u) :
    ContDiffAt ℝ ∞ (observe B F U) t := by
  have hf := (repr (hs.mono fun _ h => h.1)).smooth
  have hu := (repr (hs.mono fun _ h => h.2)).smooth
  exact ((joint_pair hf).clm_apply hu).congr_of_eventuallyEq
    (hs.mono fun _ h => (pair_rep h.1.rep h.2.rep).symm)

def decode (B : Base N) (F : Family N) (g : ℝ × ℝ → ℝ) (z : ℝ × X B) :=
  g (z.1,pair B (ref B F z.1) z.2)

lemma decode_deriv {g : ℝ × ℝ → ℝ} {Y : Line}
    (he : ∀ᶠ u in 𝓝 b, joint B F u)
    (hu : ∀ᶠ u in 𝓝 b, joint B U u)
    (hg : ContDiffAt ℝ ∞ g (b,observe B F U b))
    (hy : ∀ᶠ u in 𝓝 b, g (u,observe B F U u) = Y u) :
    deriv Y b = fderiv ℝ (decode B F g) (b,ref B U b) (1,deriv (ref B U) b) := by
  have hf := (repr he).smooth
  have ha := (repr hu).step.1.self_of_nhds
  have hd : ContDiffAt ℝ ∞ (decode B F g) (b,ref B U b) := by
    rw [observe,← pair_rep he.self_of_nhds.rep hu.self_of_nhds.rep] at hg
    exact hg.comp (f := fun z : ℝ × X B => (z.1,pair B (ref B F z.1) z.2)) _
      (contDiffAt_fst.prodMk (((joint_pair (B := B) (F := F) hf).comp (f := Prod.fst) (b,ref B U b) contDiffAt_fst).clm_apply contDiffAt_snd))
  apply HasDerivAt.deriv
  apply (((hd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt b
    ((hasDerivAt_id' b).prodMk ha)).congr_of_eventuallyEq
  filter_upwards [he,hu,hy] with t ht ht' h
  change Y t = g (t,pair B (ref B F t) (ref B U t))
  rw [pair_rep ht.rep ht'.rep]
  exact h.symm

lemma different {g : ℝ × ℝ → ℝ} {Y Z : Line} {V : Family N}
    (he : ∀ᶠ u in 𝓝 b, joint B F u)
    (hu : ∀ᶠ u in 𝓝 b, joint B U u) (hv : ∀ᶠ u in 𝓝 b, joint B V u)
    (hg : ContDiffAt ℝ ∞ g (b,observe B F U b))
    (hy : ∀ᶠ u in 𝓝 b, g (u,observe B F U u) = Y u)
    (hz : ∀ᶠ u in 𝓝 b, g (u,observe B F V u) = Z u)
    (h₀ : U b = V b) (hn : deriv Y b ≠ deriv Z b) :
    ∃ x ∈ B.d.closed, deriv (fun t => U t x) b ≠ deriv (fun t => V t x) b := by
  by_contra! hc
  have hg' : ContDiffAt ℝ ∞ g (b,observe B F V b) := by rwa [observe,← h₀]
  have h₁ : deriv (ref B U) b = deriv (ref B V) b := by
    apply ContinuousMap.ext
    intro x
    have hL := changeH_deriv ((hu.self_of_nhds x x.2).differentiableAt (by simp))
    have hR := changeH_deriv ((hv.self_of_nhds x x.2).differentiableAt (by simp))
    rw [← ((repr hu).step.2.self_of_nhds x).2,← ((repr hv).step.2.self_of_nhds x).2,
      ← hL.deriv,← hR.deriv]
    exact hc x x.2
  apply hn
  rw [decode_deriv he hu hg hy,decode_deriv he hv hg' hz,h₁,ref,ref,h₀]

end Corner.Turning
