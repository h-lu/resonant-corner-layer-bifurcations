module
public import Resonant.FiniteMean.Error
public import Resonant.Reference.Result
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

open Outside

lemma remove_loss (hf : Stage K expo n a U) (ha : b+ n*expo ≤ a) : Stage K 0 n b U := by
  induction n generalizing U a b with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ha
    exact ⟨hf.1,hf.2.lower ha⟩
  | succ n ih =>
    norm_num [expo] at ha
    refine ⟨ih hf.1 (by unfold expo; linarith),fun o => ih (hf.2 o) ?_⟩
    cases o <;> simp only [RefBuild.cost,expo] <;> linarith

lemma inner_bulk {T : Collar d} {W : Coeff N} (hd : Geometry d)
    (hw : Tube v d D T W) (hu : Preliminary d T W U) (hk : K ⊆ RefBuild.band d)
    (hc : IsCompact K) (hn : ∀ x ∈ K, 0 < surfDist d x) :
    Est K 0 3 (U - fixed d.m) := by
  have hs := hk.trans (band_region T)
  have ht (x) (hx : x ∈ K) : T.ρ x ≠ 0 := by
    have he : |T.ρ x| = surfDist d x := (T.local_info x (hs hx)).2.2.2.2.2.1
    exact abs_pos.mp ((hn x hx).trans_eq he.symm)
  have he := (hw.away hd hs hc ht).2
  intro n
  obtain ⟨l,hl⟩ := exists_nat_gt (3+n*expo)
  rw [← sub_add_sub_cancel _ (inside d T.ρ W l)]
  exact (remove_loss (((hu.inner l).restrict hk) n) (by linarith)).add (he l n)

/-- A fixed summed reference, before any controls are chosen. -/
structure Baseline (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) : Prop where
  ref : Reference v d D U
  flat : ∀ a, Est d.closed 0 a (Corner.residual d U)
  bulk : ∀ K, K ⊆ RefBuild.band d → IsCompact K → (∀ x ∈ K, 0 < surfDist d x) →
    Est K 0 3 (U - fixed d.m)

lemma baseline (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) :
    ∃ U, Baseline v d D U := by
  obtain ⟨P⟩ := layout_exists hd
  obtain ⟨W,hw⟩ := tube_exists hd hv hl P.T
  obtain ⟨H,hH,hn⟩ := P.exists_out hd
  obtain ⟨f,hf⟩ := borel hd (P.full_control hd hw hH)
    (fun l _ hh => P.normal_approx hd W H hn l hh)
  have hu := P.preliminary hd hw hH hf
  exact ⟨f,⟨hu.smooth,hu.flat,hu.weights hd hw,⟨central P.T W,hu.expansion hd hl hw⟩,
    hu.composite hd hv hl hw⟩,fun a n => remove_loss (hf.error _ n) le_rfl,
    fun _ hk => inner_bulk hd hw hu hk⟩

def ann (d : Data N) (a b : ℝ) := surfDist d ⁻¹' Icc a b

lemma ann_closed (d : Data N) (a b : ℝ) : IsClosed (ann d a b) :=
  isClosed_Icc.preimage (surfDist_cont d)

lemma ann_interior (hd : Geometry d) (hb : b < d.r₀) (a : ℝ) :
    ann d a b ⊆ d.Ω := by
  obtain ⟨T⟩ := collar hd
  exact fun x hx => (T.local_info x (hx.2.trans_lt (hb.trans T.radius))).1

lemma ann_compact (hd : Geometry d) (hb : b < d.r₀) (a : ℝ) :
    IsCompact (ann d a b) :=
  hd.compact.of_isClosed_subset (ann_closed ..) ((ann_interior hd hb a).trans subset_closure)

lemma ann_band (hd : Geometry d) (hb : b < d.r₀) (a : ℝ) :
    ann d a b ⊆ RefBuild.band d :=
  fun _ hx => ⟨subset_closure (ann_interior hd hb a hx),hx.2.trans hb.le⟩


end Corner.FiniteMean
