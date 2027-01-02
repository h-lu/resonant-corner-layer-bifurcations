module
public import Resonant.PulseTrace.Split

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
open PulseTrace

lemma denom_ceiling (hd : Geometry d) : ∃ B > 0, ∀ h ∈ Ioo (0:ℝ) 1, ∀ x ∈ d.closed,
    h+|d.q x| ≤ B := by
  obtain ⟨B,hB,hb⟩ := compact_upper hd.compact (p := fun x => |d.q x|)
    (fun x hx => (hd.gap_smooth x hx).continuousAt.abs.continuousWithinAt)
  exact ⟨1+B,by positivity,fun _ hh x hx => add_le_add hh.2.le (hb _ hx)⟩

lemma merge_rate {q : ℝ} (hC : 0 < C) (hh : 0 < h) (hb : h+|q| ≤ B) :
    A*h^3/(h+|q|) + C*h^(3:ℝ) ≤ (A+C*B)*h^3/(h+|q|) := by
  rw [add_mul,add_div]
  apply add_le_add_right
  rw [Real.rpow_ofNat,le_div_iff₀ (by positivity : 0 < h+|q|)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*h^3)).trans_eq (by ring)

lemma Piece.inner_bound (b₀ : Piece ν d D L W η K P Q U X) (hv : Calibrated ν) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ y ∈ d.surface, ∀ r, |r| < d.r₀ →
      LineField d d.surface (fun t => logs i (PulseTrace.inner ν (datum d P Q e t) D η
        (path P Q (trial U X) e t) r) h) (fun p => covNorm d p j y)
        (C*h^3/(h+|d.q (d.atR y r)|)) := by
  obtain ⟨A,hA,ha⟩ := b₀.prep.composite.2.2.2.1 i j
  obtain ⟨B,hB,hb⟩ := denom_ceiling b₀.geom
  have hu := advect_bound b₀.geom L.T b₀.bound
  obtain ⟨C,hC,hc⟩ := two_norms b₀.geom (hu.logged i) j
  have ht := trace_reg b₀.geom hv b₀.label b₀.prep.pre.smooth η 0
  refine ⟨A+C*B,by positivity,?_⟩
  filter_upwards [ha,hc,ht,small,hu.ready] with h ha hc ht hh hs e y hy r hr
  have hr' : valid d (.trace 0) h r := ⟨hr.le,by simp [sector]⟩
  let E₀ : ι × Radius d := (e,⟨r,abs_le.mp hr.le⟩)
  have hg (z) (hz : z ∈ d.surface) := read_inner (ht z hz r hr') i
  have he (t) (z) (hz : z ∈ d.surface) :
      logs i (PulseTrace.inner ν (datum d P Q e t) D η (path P Q (trial U X) e t) r) h =ᶠ[𝓝 z]
        logs i (PulseTrace.inner ν d D η U r) h + logged i (advect d (path P Q X)) E₀ t h := by
    change logs i (observed ν d D η U P Q X E₀ t) h =ᶠ[𝓝 z] _
    rw [observed_eq]
    exact logs_germ (hg z hz).2 (slice (hs E₀ t _ hz)) i
  have h₀ := hc E₀
  exact (add_trace b₀.geom (fun z hz => (hg z hz).1) h₀.1 he hy (ha _ hy r hr)
    (h₀.2 _ hy).1 (h₀.2 _ hy).2).mono
    (merge_rate hC hh.1 (hb h hh _ (at_band b₀.geom L.T hy hr.le).1))


end Corner.PulseEntry
