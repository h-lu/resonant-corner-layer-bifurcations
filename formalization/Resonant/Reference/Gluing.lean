module
public import Resonant.Reference.Regions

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
variable {A₁ A₂ G : ℕ → Family N} {D : Set (E N)} {H : Coeff N}
namespace Layout
variable (P : Layout d)

def insideSeq (W : Coeff N) := inside d P.T.ρ W
def approx (W H : Coeff N) (l : ℕ) :=
  splice P.blend (P.insideSeq W l) (P.ext H l)

lemma rho_ne (hd : Geometry d) (hx : x ∈ P.middle) : P.T.ρ x ≠ 0 := by
  have hh := P.off_middle hd hx
  exact fun he => hh.2 (((coord_zero hd (P.on_middle hx)).mp he).2)

lemma match_middle (hd : Geometry d) (hw : Tube v d D P.T W) (hH : P.Out H) :
    Controlled d P.middle 0 (P.approx W H) ∧
      ∀ l, Est P.middle 0 3 (P.approx W H l - fixed d.m) := by
  obtain ⟨h1,h2⟩ := hw.away hd P.on_middle (P.middle_compact hd)
    (fun _ hx => P.rho_ne hd hx)
  have ht : RangeData d P.middle 0 (phase d P.η) :=
    flat_range (P.off_middle hd) (P.middle_compact hd)
      (fun _ hx => phase_flat hd P.eta (P.split hd hx.2.2))
  have h3 := Outer.control hH hd (P.phase_ok hd) ht
  have h4 := fun l => Outer.far hH (P.phase_ok hd) ht l (fun _ hx =>
    P.wall.amplitude_zero hd P.cut P.ba (P.bc.trans (P.split hd hx.2.2)).le _)
  exact match_control hd (P.off_middle hd) (P.middle_compact hd)
    (fun _ hx => P.blend_reg _ (P.on_middle hx)) h1 h3 h2 h4

lemma full_control (hd : Geometry d) (hw : Tube v d D P.T W) (hH : P.Out H) :
    Controlled d d.closed expo (P.approx W H) := by
  have h1 : Controlled d P.innerSet expo (P.approx W H) :=
    ((hw.full hd P.on_inner (P.inner_compact hd)).loss (by norm_num [expo])).congr
      fun _ => P.at_inner _ _
  have h2 := (P.match_middle hd hw hH).1.loss expo_pos.le
  have h3 : Controlled d P.outerSet expo (P.approx W H) :=
    (Outer.control hH hd (P.phase_ok hd)
      ((P.phase_ok hd).range (P.off_outer hd) (P.outer_compact hd))).congr
        fun _ => P.at_outer _ _
  exact ((h1.join h2).join h3).restrict P.covers

lemma wall_control (hd : Geometry d) (hH : P.Out H) (W : Coeff N) (l : ℕ) :
    Est (rim d P.b) expo 3 (P.approx W H l - (fixed d.m + P.leadingHead)) := by
  have ht := (P.phase_ok hd).range (P.rim_off hd) (compact_rim hd P.b)
  refine (Outer.first_error hH (P.phase_ok hd) ht l).congr (Near.sub ?_ (Near.refl _ _))
  exact (P.at_outer (P.insideSeq W l) (P.ext H l)).mono fun _ hs _ hx =>
    hs _ (P.rim_subset hd hx)

lemma far_control (hd : Geometry d) (hw : Tube v d D P.T W) (hH : P.Out H) (l : ℕ) :
    Est (Far d P.b) expo 3 (P.approx W H l - fixed d.m) := by
  have hc := P.far_compact hd
  have h1 : Est (P.innerSet ∩ Far d P.b) expo 3 (P.approx W H l - fixed d.m) := by
    have hn : ∀ x ∈ P.innerSet ∩ Far d P.b, P.T.ρ x ≠ 0 := by
      intro x hx he
      have hy := (coord_zero hd (P.on_inner hx.1)).mp he
      exact hx.2.1.2 ⟨x,hy,0,abs_lt.mp (by rw [abs_zero]; exact hd.tube.1),
        by simp [Data.atR]⟩
    have hu := (hw.away hd (inter_subset_left.trans P.on_inner)
      ((P.inner_compact hd).inter hc) hn).2 l
    apply (hu.loss (by norm_num [expo] : 0 ≤ expo)).congr
    exact Near.sub ((P.at_inner _ _).mono fun _ hs _ hx => hs _ hx.1) (Near.refl _ _)
  have h2 := ((P.match_middle hd hw hH).2 l).loss expo_pos.le
  have h3 : Est (P.outerSet ∩ Far d P.b) expo 3 (P.approx W H l - fixed d.m) := by
    have ht := (P.phase_ok hd).range (inter_subset_left.trans (P.off_outer hd))
      ((P.outer_compact hd).inter hc)
    have hu := Outer.far hH (P.phase_ok hd) ht l fun _ hx =>
      P.wall.amplitude_zero hd P.cut P.ba hx.2.2 _
    apply hu.congr
    exact Near.sub ((P.at_outer _ _).mono fun _ hs _ hx => hs _ hx.1) (Near.refl _ _)
  refine ((h1.join h2).join h3).restrict fun x hx => ?_
  rcases P.covers hx.1.1 with (hy|hy)|hy
  · exact Or.inl (Or.inl ⟨hy,hx⟩)
  · exact Or.inl (Or.inr hy)
  exact Or.inr ⟨hy,hx⟩

lemma normal_approx (hd : Geometry d) (W H : Coeff N)
    (hn : ∀ l, ∀ h > 0, Neumann d (P.ext H l h)) (l : ℕ) (hh : 0 < h) :
    Neumann d (P.approx W H l h) := by
  intro x hx n hn'
  have hy : x ∈ rim d P.b := ⟨frontier_subset_closure hx,(infDist_zero_of_mem hx).trans_le P.cut.1.le⟩
  have he : P.approx W H l h =ᶠ[𝓝 x] P.ext H l h := by
    filter_upwards [P.blend_zero (P.rim_subset hd hy)] with z hz
    simp [approx,splice,fixed,hz]
  rw [he.fderiv_eq]
  exact hn _ _ hh _ hx _ hn'

end Layout

end Corner.RefBuild
