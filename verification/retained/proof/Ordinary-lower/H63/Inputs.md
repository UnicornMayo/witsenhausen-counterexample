# Inputs, in source order

All paths are relative to the project root. H denotes proof/Ordinary-lower/H63, particularly Measured-wings.pdf. H58, H59, H60 and H62 are Departure-contacts, Departure-layers, Terminal-chords and Persistence in H. I60 and K75 below are early63/proofs/Contacts.pdf and early63/proofs/Proof.pdf in H. The guide and Addenda remain in force. For the ten comparisons of H59 use Section 5 of the entry supplement, retaining H59 §4 for their order and hypotheses.

## Before the first trial

1. Work with one square-integrable, almost surely contact-realizing sender for \(N(0,25)\), independent standard noise, \(a=.04\) and the original full posterior. Use the two orientations of this law. Reflect source, action, observation and report together. Use only the entry conditions of H, Theorem 1, including strict span and the four consecutive-center rows supplied by E.1. For the argument with slack keep \(B(T)\le.00025439\) on \([10.25,27.66]\) on both sides. At a minimum \(B(T)\le0\). The checker covers possible parameters through 27.70, but no saving bound beyond 27.66 is invoked.
2. By I60 and H §1 the first center beyond 7.50 is \(m\in(7.50,15.20]\), incoming distance \(c\in(2.38,4.19)\), incoming gap above 5.08. For \(m\le10.40\) and \(10.40<m\le11.65\) the error caps .11 and .13 follow from the predecessor bounds 4.70 and 5.95. Else use .17. Keep I60's short-or-far dichotomy, displacement and movement bounds, and the first-far-contact construction by closed graph. Strict order across distinct source points gives both extreme traces and orders every subsequent action beyond each tied far contact.
3. First exclude persistence through \(R\) by H62. Its cut is \(y+R-.25\), a different intervention. Earlier actions lie below \(y-4\) by the incoming gap and the branch through \(y\). The allowed incoming distances are 4.19 in row 1 and 4.36 in rows 2–3. The inward trace supplies the old cost even at a tie exactly at \(R\). At the actual first far contact use H59 unprimed, then the first I60 separated estimate on the entire occupied image, then H59 primed in A–C and the second separated estimate. H §1 supplies the following inputs before occupation.

| Row by \(y\) | \(R\) | First far lower | Final far lower | Second slope upper |
|---|---:|---:|---:|---:|
| A through 10.40 | 4 | 4.30 | 4.53 | .04619 |
| B through 11.65 | 4.15 | 4.59 | 4.75 | .039573 |
| C through 15.20 | 4.15 | 4.67 | 4.78 | .039573 |
| D above 15.20 | 4.40 | 4.96 | 4.96 | .039609 |

H59 radius rows 1 and 2 give \(r>2.75\), or row 3 gives \(r>2.85\) for an actual terminal departure. Row A uses \(.04619(4.19+4)<.386\) and \(.04619(4.19)<.201\). Elsewhere at the trials use \(.039675(4.36+4.40)<.386\) and \(.039675(4.36)<.201\). Hence the hypotheses of Proposition 1.1 hold, with \(S\ge y+4.53\) after the cut. A support gap means the essential supremum strictly before entry is below the entering branch trace by that amount. The matched action is an average on the branch and hence no smaller than the trace. This gives the bound \(b-4.92\) for every earlier population, including the other wing. It uses the *incoming* gap only.

For slopes after separation use Supplement I, Theorem 4, in all five cases. Section 6 of the entry supplement evaluates the signed integrals and proves the slope bounds by testing endpoints. At the measurement cutoff in H60 use both one-sided estimates of Supplement I §6.2 at the actual gap 5.27 and retain the full outward term. Separation.py checks these comparisons. The historical checks I62/slopes/slopes.py and H63/early63/upper.py run with --all.

## What attachment still needs

Fix the original sender. Proposition 1.1 forces mass in the first outward component and puts its center \(n\) below the required spacing cap. Unused components count. The proof of positive mass does not assume that \(n\) itself carries an atom. At source \(n\) a competitor has error at most .17 and distance at most \(\sqrt{.17/.04}<3.60\). Separation puts it in the same component, where minimality of \(e(n)\) and movement make \(n\) the unique contact. If \(n\le T\), the old short branch would supply a different contact there, including the inward trace when \(n=T\). Thus \(T<n\).

Use the two far-contact rows of Appendix E.2 in place of H58, Theorem 3, with both center errors at most .17, the diagonal contacts, \(2.75<r\le R\), the first true cut \(T<n\), the preliminary short trace, and the following data. The displacement factor is needed on the last \(c_0\) of incoming length and through \(T\). The preliminary and final bounds apply to **every** far contact at \(T\), including unused ties.

| Application | \(y\) at least | \(c_0\) | Factor | \(R\) | Spacing upper | Preliminary far | Final far |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(m\) | 7.50 | 2.38 | .047 | 4.15 | 8.06 | 4.53 | 5.10 |
| \(n_1\) or short extension | 12.60 | 2.08 | .040 | 4.40 | 8.60 | 4.78 | 5.45 |

Order bounds every far contact above by \(n\). The remaining distances are below 2.96 and 3.15, respectively. The new center is nearer. Apply the two-center part of Supplement I, Theorem 3, with both risks bounded by .17 and spacing at most 8.60. Strict convexity gives one outgoing contact, even if the incoming length exceeds 4.40. The I60 movement comparison on both sides gives the intervals below. Do not assume a short-contact error cap at any untested outgoing contact.

* First obtain \(12.60<n_1<23.26\), \(2.08<c(n_1)<4.36\). In A improve the old branch slope only **after** the far bound 5.10. The completed gap exceeds \(5.10-.039675(4.15)>4.92\). This licenses the same incoming-gap price at \(n_1\). Both old earlier geometries are covered, regardless of whether \(n_1-m\) reaches 5.46.
* At \(n_1\) use H62 row 2 or 3 and H59 C or D. If \(n_1\le15.20\) retain the stronger spacing 8.06, even though the second far-contact row allows 8.60. Now \(18.05<n_2<31.86\), \(2.28<c(n_2)<4.61\), with gap above \(5.45-.039675(4.40)>5.27\). The two true cuts are in \((10.25,27.66)\). The H62 persistence cuts are also inside the allowed interval.
* H §4 stops at the first far contact or radius 4.40. Equality counts as a real departure. In the absence of departure through the cap one has \(n_2>23.26\). Indeed otherwise spacing is below 8.06 by the stronger test at \(n_1\le15.20\), or by subtraction when \(n_1>15.20\). Then \(c(n_2)<4.36\) by movement, contradicting H62 row 3. For a censored end keep the real, possibly abutting ray in H60. No successor test applies at an artificial cut.

## Short right side through \(\beta=1.65\)

Use the same signed middle mean on both sides, counted once. Keep L63 and verification/methods/joincheck.py, function extension, on the **closed** initial range \([-.012,1.65]\). These yield \(\beta>.68\), \(21<u_3<22.68\), \(17.55<t_2<19.24\), \(3.25<u_3-t_2<3.68\) and the other E.3 pair bounds. H p. 8 gives \(|u_3-y|<.196\) even before deciding if this measurement was censored. Thus \(20.804<y<22.876\), \(3.054<c<3.876\), and the incoming gap exceeds 5.27.

H62 row 3 forces a true departure strictly before the cap. Row D and H59 radius row 3 give \(2.85<r<4.40\), \(23.654<T<27.276\), all far contacts beyond \(y+4.96\), slope below .039609. Width is below .328 and inward displacement below .154. Proposition 1.1 now applies with spacing 8.60. The second far-contact row of Appendix E.2 applies again, giving \(26.254<y'<31.476\) and gap above 5.27. Keep both H §4 terminal alternatives there. The remaining L63 inputs and row change in E.3 are untouched, including the relaxed right first-center restriction. No rank cost, earlier mass, or posterior term is dropped in passing from eight groups to nine.

All geometric results just cited are retained inputs. The new checker verifies the scalar implications for the trial. For these contacts use the projection of H58, Lemma 2, with the binary bound in Far.py and the moment refinements in Attachment.py. This replaces the numerical checks for H58, Theorem 3. Keep the geometric implications of H59, H60, H62, the initial L63 estimates and the entry graph. Appendix E.3 of the article gives the common projection updates used after these initial estimates.
