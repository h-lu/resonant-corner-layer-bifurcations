module
public import Resonant.Reference.Flat

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}

def band (d : Data N) := {x ∈ d.closed | surfDist d x ≤ d.r₀}
def Relative (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) :=
  ∀ l : ℕ, Est (band d) expo (l+2) (f - inside d T.ρ W l)

structure Preliminary (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) : Prop where
  smooth : SmoothN d f
  flat : ResidualFlat d f
  inner : Relative d T W f
  outer : Est (d.closed \ d.strip) expo 1 (f - fixed d.m)
  boundary : ∃ χ b, Cut χ b ∧ BoundaryCollar d b ∧ AtWall d χ b f ∧ AwayError d b f

lemma band_compact (hd : Geometry d) : IsCompact (band d) :=
  hd.compact.inter_right (isClosed_le (surfDist_cont d) continuous_const)

lemma band_region (T : Collar d) : band d ⊆ region T := fun _ hx => hx.2.trans_lt T.radius

lemma at_band (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (hr : |r| ≤ d.r₀) :
    d.atR y r ∈ band d := by
  have hs := (infDist_le_dist_of_mem hy).trans ((tube_distance hd hy r).trans_le hr)
  exact ⟨subset_closure (T.local_info _ (hs.trans_lt T.radius)).1,hs⟩

namespace Layout
variable (P : Layout d)

lemma head_bound (hd : Geometry d) : Est (rim d P.b) expo 1 P.leadingHead := by
  have ht := P.wall.amplitude_reg hd P.eta P.short P.cut
  have hw := Packet.wave ht (Modes.wave 1 le_rfl 0)
  have he := (P.phase_ok hd).range (P.rim_off hd) (compact_rim hd P.b)
  have hg := (eps_est _ _).times (he.test _ hw) (c := 1) (by norm_num [expo])
  exact hg.congr (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => by
    simp [leadingHead,headTerm,scan,eps,sample,wave,pulse,mul_assoc])

lemma relative (hs : Summed d (P.approx W H) f) : Relative d P.T W f := by
  intro l
  apply ((hs.rem l).restrict (K := band d) (fun _ hx => hx.1)).congr
  apply Near.sub (Near.refl _ _)
  have he := (P.at_inner (P.insideSeq W l) (P.ext H l)).symm
  exact he.mono fun _ hv x hx => hv x ⟨hx.1,hx.2.trans P.small.le⟩

lemma preliminary (hd : Geometry d) (hw : Tube v d D P.T W) (hH : P.Out H)
    (hs : Summed d (P.approx W H) f) : Preliminary d P.T W f := by
  have hf : Est (Far d P.b) expo 3 (f - fixed d.m) := by
    rw [← sub_add_sub_cancel _ (P.approx W H 1)]
    exact (((hs.rem 1).restrict (K := Far d P.b) (fun _ hx => hx.1.1)).lower (by norm_num)).add
      (P.far_control hd hw hH 1)
  have hg : Est (rim d P.b) expo 3 (f - (fixed d.m + P.leadingHead)) := by
    rw [← sub_add_sub_cancel _ (P.approx W H 1)]
    exact (((hs.rem 1).restrict (K := rim d P.b) (fun _ hx => hx.1)).lower (by norm_num)).add
      (P.wall_control hd hH W 1)
  refine ⟨hs.smooth,hs.flat,P.relative hs,?_,P.χb,P.b,P.cut,P.bdry hd,
    P.at_wall hd hg,away_error hd hf⟩
  have hr : Est (rim d P.b) expo 1 (f - fixed d.m) := by
    rw [show f - fixed d.m = f - (fixed d.m + P.leadingHead) + P.leadingHead by abel]
    exact (hg.lower (by norm_num)).add (P.head_bound hd)
  refine (hr.join (hf.lower (by norm_num))).restrict fun x hx => ?_
  exact (le_total (bdryDist d x) P.b).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx,h⟩)

end Layout

lemma preliminary_exists (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) :
    ∃ T : Collar d, ∃ W f, Tube v d D T W ∧ Preliminary d T W f := by
  obtain ⟨P⟩ := layout_exists hd
  obtain ⟨W,hw⟩ := tube_exists hd hv hD P.T
  obtain ⟨H,hH,hn⟩ := P.exists_out hd
  obtain ⟨f,hf⟩ := borel hd (P.full_control hd hw hH)
    (fun l _ hh => P.normal_approx hd W H hn l hh)
  exact ⟨P.T,W,f,hw,P.preliminary hd hw hH hf⟩

end Corner.RefBuild
