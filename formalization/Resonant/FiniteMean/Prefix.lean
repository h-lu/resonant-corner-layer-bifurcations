module
public import Resonant.FiniteMean.Stage
public import Resonant.Annulus.Construct
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

def prefixMap (p : Pulses N) (i : ℕ) := fun u => prior p u i

lemma prefix_bound (hd : Geometry d) (q : Terms p) (i : ℕ) :
    Bound d.closed 0 (held (prefixMap p i)) := by
  have he : held (prefixMap p i) = ∑ j ∈ Finset.range i,
      (atom (fun u => (u j).1) (fixed (left p j)) +
       atom (fun u => (u j).2) (fixed (right p j))) := by
    funext u h x
    simp only [held,fixed,prefixMap,prior,Finset.sum_apply,Annulus.split,atom,Pi.add_apply,
      Pi.smul_apply]
  rw [he]
  apply Bound.sum
  intro j _
  exact .add (.term (coeff_coord j).1 (fixed_est hd.compact
    fun _ _ => (q.one j).reg.contDiffAt)) (.term (coeff_coord j).2 (fixed_est hd.compact
    fun _ _ => (q.two j).reg.contDiffAt))

lemma prefix_same (p : Pulses N) (he : ∀ j < i, u j = w j) :
    prefixMap p i u = prefixMap p i w := by
  unfold prefixMap prior
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Annulus.split,Annulus.split,he j (Finset.mem_range.mp hj)]

open Outside
variable {A₀ : Frame d D ρ} {Ψ₀ : ℕ → Field N} {I : ℕ → ℕ}

lemma radial (A₀ : Frame d D ρ) (hd : Geometry d) (hl : Label d D)
    (ht : Radii d χ₁ χ₂ a b)
    {χ : Line} (hm : χ ∈ ({χ₁,χ₂} : Set Line)) (hh : 0 < h)
    (hx : A₀.gate x ≠ 0) (hz : rescale χ A₀.phase h x ≠ 0) :
    x ∈ ann d (a*h) A₀.outer := by
  obtain ⟨y,hy,t,ht',rfl⟩ := A₀.inner.supp (subset_tsupport _ hx)
  have hu := abs_le.mpr ht'
  have he := (read_coord hl A₀.outerCut A₀.tube hy hu).1
  have hs := (ht.bounds χ hm y (hl.1 hy) h hh t (by
    simpa only [rescale,Frame.phase,he,Zoom.root] using hz)).1
  have hp := (mul_pos ht.pos hh).trans_le hs
  have hr := hu.trans_lt (A₀.inner.stop.trans A₀.tube.radius)
  have hc := (A₀.tube.local_info _ (atR_mem hd (hl.1 hy) hr)).2.2.2.2.2.1
  rw [(A₀.tube.inverse y (hl.1 hy) t hr).1,abs_of_pos hp] at hc
  exact ⟨hs.trans_eq hc,hc.ge.trans ht'.2⟩

def familyAt (A₀ : Frame d D ρ) (H : ℕ → ℝ) (J : ℕ) (L : ℝ)
    (χ₁ χ₂ : Line) (Ψ₀ : ℕ → Field N) (I : ℕ → ℕ) :=
  pulses H J L χ₁ χ₂ Ψ₀ (one A₀ χ₁ H Ψ₀) (two A₀ χ₂ H) I

lemma prefix_ring (A₀ : Frame d D ρ) (hd : Geometry d) (hl : Label d D)
    (ht : Radii d χ₁ χ₂ a b) (hh : Down H) (hi : StrictMono I) (i : ℕ) (J : ℕ)
    (L : ℝ) (Ψ₀ : ℕ → Field N) :
    OnRing (ann d (a*H (I i)) A₀.outer)
      (held (prefixMap (familyAt A₀ H J L χ₁ χ₂ Ψ₀ I) i)) := by
  intro x hx u h
  filter_upwards [(ann_closed d (a*H (I i)) A₀.outer).isOpen_compl.eventually_mem hx]
    with y hy
  simp only [held,prefixMap,fixed,prior,Finset.sum_apply,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have he (χ) (hm : χ ∈ ({χ₁,χ₂} : Set Line)) (hg : A₀.gate y ≠ 0) :
      rescale χ A₀.phase (H (I j)) y = 0 := by
    by_contra hn
    have hz := radial A₀ hd hl ht hm (hh.1 _) hg hn
    exact hy ⟨(mul_le_mul_of_nonneg_left (hh.2.1
      (hi (Finset.mem_range.mp hj)).le) ht.pos.le).trans hz.1,hz.2⟩
  by_cases hg : A₀.gate y = 0
  · simp [Pulses.term,familyAt,pulses,one,two,Frame.first,Frame.second,hg]
  simp [Pulses.term,familyAt,pulses,one,two,Frame.first,Frame.second,
    he χ₁ (by simp) hg,he χ₂ (by simp) hg]


end Corner.FiniteMean
